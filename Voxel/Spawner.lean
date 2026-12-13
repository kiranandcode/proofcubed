import Voxel.JavaRandom
import Voxel.Pos

namespace Voxel.Spawner

structure Site where
  feet : Pos
  yaw : Int
  deriving BEq, Repr, Inhabited

def active (pos feet : Pos) : Bool :=
  let d := fun (p a : Int) => (p*1000+500-a)^2
  d pos.x feet.x + d pos.y feet.y + d pos.z feet.z < 16000^2

def intersects (a : Pos) (radius height : Int) (lo hi : Pos) : Bool :=
  a.x-radius < hi.x && lo.x < a.x+radius && a.z-radius < hi.z && lo.z < a.z+radius &&
  a.y < hi.y && lo.y < a.y+height

def inCensus (pos body : Pos) (radius height : Int) : Bool :=
  intersects body radius height ⟨(pos.x-8)*1000,(pos.y-4)*1000,(pos.z-8)*1000⟩
    ⟨(pos.x+9)*1000,(pos.y+5)*1000,(pos.z+9)*1000⟩

private def unit53 : StateM Nat Nat := do
  let hi ← JavaRandom.bits 26
  let lo ← JavaRandom.bits 27
  return hi*2^27+lo

private def horizontal (base : Int) : StateM Nat Int := do
  let a ← unit53
  let b ← unit53

  let offset := (a.toFloat/9007199254740992-b.toFloat/9007199254740992)*4
  return ((base.toInt64.toFloat+offset)*1000).floor.toInt64.toInt

def yawDegrees (u : Nat) : Int :=

  let angle : Float32 := u.toFloat.toFloat32 / 16777216 * 360
  angle.toFloat.floor.toInt64.toInt

def rollSite (pos : Pos) : StateM Nat Site := do
  let x ← horizontal pos.x
  let y := pos.y + (← JavaRandom.bounded 3) - 1
  let z ← horizontal pos.z
  let yaw := yawDegrees (← JavaRandom.bits 24)
  return ⟨⟨x,1000*y,z⟩,yaw⟩

private def advanceRng : Nat → Nat → Nat
  | 0,s => s
  | k+1,s => advanceRng k (JavaRandom.step s)

private def resetDelay : StateM Nat Nat := do
  return 200 + (← JavaRandom.bounded 600)

structure Result where
  delay : Int
  births : List Site
  deriving Repr, Inhabited

private def trials (sample : StateM Nat Site) (reset : StateM Nat Nat) (accept : Nat → List Site → Site → Bool) (initial : Nat) :
    Nat → Nat → List Site → Nat → StateM Nat Result
  | 0,_,born,delay => fun rng => (⟨delay,born.reverse⟩,rng)
  | n+1,i,born,delay => fun rng =>
    if initial+born.length ≥ 6 then
      let r := reset rng
      (⟨r.1,born.reverse⟩,r.2)
    else
      let r := sample rng
      if accept i born r.1 then
        let next := reset (advanceRng 60 r.2)
        trials sample reset accept initial n (i+1) (r.1::born) next.1 next.2
      else trials sample reset accept initial n (i+1) born delay r.2

private def waiting (sample : StateM Nat Site) (reset : StateM Nat Nat) (ok : Nat → List Site → Site → Bool) (nearby : Nat)
    (start : Nat × Nat) : Result × Nat :=
  if start.1 > 0 then (⟨(start.1-1:Nat),[]⟩,start.2)
  else trials sample reset ok nearby 4 0 [] 0 start.2

def tick (pos feet : Pos) (delay : Int) (nearby : Nat) (accept : Nat → List Site → Site → Bool)
    (rng : Nat) : Result × Nat :=
  if !active pos feet then (⟨delay,[]⟩,rng) else
  let next := advanceRng 3 rng
  let start := if delay == -1 then resetDelay next else (delay.toNat,next)
  waiting (rollSite pos) resetDelay accept nearby start

theorem inactive (p feet : Pos) (delay : Nat) (n seed) (ok)
    (far : active p feet = false) :
    tick p feet delay n ok seed = (⟨delay,[]⟩,seed) := by simp [tick,far]

private theorem trials_bound (sample : StateM Nat Site) (reset : StateM Nat Nat) (ok) (n fuel i : Nat) (born : List Site) (delay rng : Nat) :
    ((trials sample reset ok n fuel i born delay rng).1.births.length ≤ born.length+fuel) ∧
    ((trials sample reset ok n fuel i born delay rng).1.births.length ≤ max born.length (6-n)) := by
  induction fuel generalizing i born delay rng with
  | zero => simp [trials,Nat.le_max_left]
  | succ k ih =>
    unfold trials
    by_cases full : n + born.length ≥ 6
    · simp [full,Nat.le_max_left]
    · simp only [full, ↓reduceIte]
      let site := (sample rng).1
      let r := (sample rng).2
      split
      · obtain ⟨h₁,h₂⟩ := ih (i+1) (site::born) (reset (advanceRng 60 r)).1 (reset (advanceRng 60 r)).2
        dsimp only [site,r,List.length_cons] at h₁ h₂
        constructor <;> omega
      · obtain ⟨h₁,h₂⟩ := ih (i+1) born delay r
        dsimp only [r] at h₁ h₂
        constructor <;> omega

private theorem waiting_bound (sample : StateM Nat Site) (reset : StateM Nat Nat) (ok) (nearby) (start : Nat × Nat) :
    (waiting sample reset ok nearby start).1.births.length ≤ 4 ∧
    (waiting sample reset ok nearby start).1.births.length ≤ 6-nearby := by
  unfold waiting
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact (trials_bound sample reset ok nearby 4 0 [] 0 start.2)

theorem tick_capacity (p feet : Pos) (delay : Int) (nearby rng : Nat) (ok) :
    (tick p feet delay nearby ok rng).1.births.length ≤ 4 ∧
    (tick p feet delay nearby ok rng).1.births.length ≤ 6-nearby := by
  unfold tick
  split
  · simp
  · exact waiting_bound _ _ _ _ _

theorem saturated (p eye : Pos) (delay : Int) (nearby rng : Nat) (ok)
    (cap : 6 ≤ nearby) : (tick p eye delay nearby ok rng).1.births = [] := by
  have h := (tick_capacity p eye delay nearby rng ok).2
  apply List.length_eq_zero_iff.mp
  omega

def lightAllows (sky effective rng : Nat) : Bool :=
  let skyRoll := JavaRandom.bounded 32 rng
  sky ≤ skyRoll.1 && effective ≤ (JavaRandom.bounded 8 skyRoll.2).1

private theorem lightRoll_bound (rng : Nat) : (JavaRandom.bounded 8 rng).1 < 8 := by
  change 8*(JavaRandom.step rng / 2^17)/2^31 < 8
  have q : JavaRandom.step rng / 2^17 < 2^31 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (JavaRandom.step_range rng)
  exact (Nat.div_lt_iff_lt_mul (by decide)).2 (Nat.mul_lt_mul_of_pos_left q (by decide))

theorem bright_rejected (sky light rng : Nat) (h : 8 ≤ light) : lightAllows sky light rng = false := by
  have small := lightRoll_bound (JavaRandom.bounded 32 rng).2
  simp [lightAllows,show ¬ light ≤ (JavaRandom.bounded 8 (JavaRandom.bounded 32 rng).2).1 by omega]

end Voxel.Spawner
