import Voxel.World
import Lean.Data.Json

namespace Voxel.Physics
open Lean

structure Body where
  x : Int := 0
  y : Int := 0
  z : Int := 0
  vy : Int := 0
  grounded : Bool := false
  jumpHeld : Bool := false
  impulseX : Int := 0
  impulseZ : Int := 0
  swimPhase : Nat := 0
  sneakReleaseMs : Nat := 300
  deriving Repr, BEq, DecidableEq, Inhabited, ToJson

instance : FromJson Body where
  fromJson? raw := do
    let j := (Json.mkObj [("impulseX",toJson (0:Int)),("impulseZ",toJson (0:Int)),("swimPhase",toJson (0:Nat)),("sneakReleaseMs",toJson (300:Nat))]).mergeObj raw
    return { x := ← j.getObjValAs? Int "x", y := ← j.getObjValAs? Int "y", z := ← j.getObjValAs? Int "z",
             vy := ← j.getObjValAs? Int "vy", grounded := ← j.getObjValAs? Bool "grounded",
             jumpHeld := ← j.getObjValAs? Bool "jumpHeld", impulseX := ← j.getObjValAs? Int "impulseX",
             impulseZ := ← j.getObjValAs? Int "impulseZ", swimPhase := (← j.getObjValAs? Nat "swimPhase")%100,
             sneakReleaseMs := min 300 (← j.getObjValAs? Nat "sneakReleaseMs") }

structure Input where
  forward : Int := 0
  strafe : Int := 0
  yaw : Int := 0
  jump : Bool := false
  sneak : Bool := false
  deriving Repr, Inhabited

structure Result where
  body : Body
  impactSpeed : Nat
  damage : Nat
  deriving Repr, Inhabited

def tickMillis : Nat := 20
def radius : Int := 300
def height : Int := 1750
def eyeHeight : Int := 1620

def spawn (p : Pos) : Body :=
  { x := 1000*p.x+500, y := 1000*p.y, z := 1000*p.z+500, grounded := true }

def Body.cell (b : Body) : Pos := ⟨b.x/1000, b.y/1000, b.z/1000⟩

def Body.sneaking (b : Body) : Bool := b.sneakReleaseMs == 0

def Body.eyeDrop (b : Body) : Int := #[80,32,13,5,2,1][b.sneakReleaseMs/50]?.getD 0

def Body.eye (b : Body) : Int × Int × Int := (b.x, b.y + eyeHeight-b.eyeDrop, b.z)

def overlapsCell (b : Body) (p : Pos) : Bool :=
  b.x - radius < 1000*(p.x+1) && 1000*p.x < b.x + radius &&
  b.y < 1000*(p.y+1) && 1000*p.y < b.y + height &&
  b.z - radius < 1000*(p.z+1) && 1000*p.z < b.z + radius

private def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

private theorem allBelow_spec (f : Nat → Bool) (n : Nat) :
    allBelow f n = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn,rest⟩ k hk
      by_cases same : k = n
      · simpa [same] using hn
      · exact rest k (by omega)
    · intro h
      exact ⟨h n (by omega), fun k hk => h k (by omega)⟩

private def allCells (lo hi : Int) (f : Int → Bool) : Bool :=
  allBelow (fun j => f (lo/1000+j)) (((hi-1)/1000-lo/1000+1).toNat)

private theorem allCells_spec (lo hi : Int) (f : Int → Bool) :
    allCells lo hi f = true ↔ ∀ i : Int, lo < 1000*(i+1) → 1000*i < hi → f i = true := by
  rw [allCells, allBelow_spec]
  constructor
  · intro check i hlo hhi
    let k := (i-lo/1000).toNat
    have idx : lo/1000 + (k : Int) = i := by dsimp [k]; omega
    rw [← idx]
    apply check
    dsimp [k]
    omega
  · intro check k hk
    apply check <;> omega

def clearAt (material : Block) (feet cellY : Int) : Bool :=
  material.passable || (material == .soulSand && decide (cellY*1000+875 ≤ feet)) ||
    (material.isSnow && decide (cellY*1000+500 ≤ feet))

def clearVolume (w : World) (x0 x1 y0 y1 z0 z1 : Int) : Bool :=
  allCells x0 x1 fun x => allCells y0 y1 fun y => allCells z0 z1 fun z => clearAt (w.get ⟨x,y,z⟩) y0 y

theorem clearVolume_sub {w : World} {x0 x1 y0 y1 z0 z1 a b c d e f : Int}
    (clear : clearVolume w x0 x1 y0 y1 z0 z1 = true)
    (bounds : x0 ≤ a ∧ b ≤ x1 ∧ y0 ≤ c ∧ d ≤ y1 ∧ z0 ≤ e ∧ f ≤ z1) :
    clearVolume w a b c d e f = true := by
  simp only [clearVolume,allCells_spec] at clear ⊢
  intro x hx0 hx1 y hy0 hy1 z hz0 hz1
  have larger := clear x (by omega) (by omega) y (by omega) (by omega) z (by omega) (by omega)
  simp only [clearAt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at larger ⊢
  rcases larger with (h | ⟨sand,surface⟩) | ⟨snow,surface⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨sand,by omega⟩)
  · exact Or.inr ⟨snow,by omega⟩

private def clearBox (w : World) (x y z : Int) : Bool :=
  clearVolume w (x-radius) (x+radius) y (y+height) (z-radius) (z+radius)

def canOccupy (w : World) (b : Body) : Bool := clearBox w b.x b.y b.z

theorem canOccupy_iff (w : World) (b : Body) :
    canOccupy w b = true ↔ ∀ p, overlapsCell b p = true → clearAt (w.get p) b.y p.y = true := by
  simp only [canOccupy, clearBox, clearVolume, allCells_spec]
  constructor
  · intro check p hit
    simp [overlapsCell] at hit
    obtain ⟨⟨⟨⟨⟨lx,hx⟩,ly⟩,hy⟩,lz⟩,hz⟩ := hit
    exact check p.x lx hx p.y ly hy p.z lz hz
  · intro check px lx hx py ly hy pz lz hz
    exact check ⟨px,py,pz⟩ (by simp [overlapsCell, lx,hx,ly,hy,lz,hz])

def supported (w : World) (b : Body) : Bool :=
  !clearBox w b.x (b.y-1) b.z

inductive Axis where | x | y | z deriving Repr

private def shift (b : Body) (a : Axis) (d : Int) : Body :=
  match a with
  | .x => { b with x := b.x+d }
  | .y => { b with y := b.y+d }
  | .z => { b with z := b.z+d }

private def clearance (b : Body) (a : Axis) (positive : Bool) : Int :=
  let (lo, hi) := match a with
    | .x => (b.x-radius, b.x+radius)
    | .y => (b.y, b.y+height)
    | .z => (b.z-radius, b.z+radius)
  if positive then (-hi)%1000 else -(lo%1000)

private def clipDown (w : World) (b : Body) (d : Int) : Body :=

  let target := b.y+d
  let whole := target + (-target)%1000
  let sand := target + (875-target)%1000
  let first := {b with y := min whole sand}
  let second := {b with y := max whole sand}
  if first.y ≤ b.y && canOccupy w first then first
  else if second.y ≤ b.y && canOccupy w second then second else b

private theorem clipDown_clear (w : World) (b : Body) (d : Int) (h : canOccupy w b = true) :
    canOccupy w (clipDown w b d) = true := by
  unfold clipDown
  dsimp only
  split
  · simp_all only [Bool.and_eq_true]
  · split
    · simp_all only [Bool.and_eq_true]
    · exact h

private def descending (a : Axis) (d : Int) : Bool := (a matches .y) && d < 0

private def sweepN (w : World) (a : Axis) : Nat → Body → Int → Body
  | 0, b, _ => b
  | fuel+1, b, remaining =>
    let d := max (-1000) (min 1000 remaining)
    let next := shift b a d
    if canOccupy w next then sweepN w a fuel next (remaining-d)
    else if descending a d then clipDown w b d
    else
      let clipped := shift b a (clearance b a (d > 0))
      if canOccupy w clipped then clipped else b

def sweep (w : World) (b : Body) (a : Axis) (d : Int) : Body :=
  sweepN w a ((d.natAbs+999)/1000) b d

private theorem sweepN_clear (w : World) (a : Axis) (n : Nat) (b : Body) (d : Int)
    (h : canOccupy w b = true) : canOccupy w (sweepN w a n b d) = true := by
  induction n generalizing b d with
  | zero => exact h
  | succ n ih =>
    simp only [sweepN]
    split
    · exact ih _ _ ‹_›
    · split
      · apply clipDown_clear; exact h
      · split <;> assumption

theorem sweep_clear (w : World) (b : Body) (a : Axis) (d : Int) (h : canOccupy w b = true) :
    canOccupy w (sweep w b a d) = true := sweepN_clear _ _ _ _ _ h

def ledgeProbe (b : Body) (dx dz : Int) : Body :=
  {b with x := b.x+dx,y := b.y-1000,z := b.z+dz}

def ledgeSupport (w : World) (b : Body) (dx dz : Int) : Bool :=
  !canOccupy w (ledgeProbe b dx dz)

theorem ledgeSupport_has_solid (w : World) (b : Body) (dx dz : Int)
    (found : ledgeSupport w b dx dz = true) :
    ∃ p, overlapsCell (ledgeProbe b dx dz) p = true ∧ (w.get p).passable = false := by
  apply Classical.byContradiction
  intro absent
  have clear := (canOccupy_iff w (ledgeProbe b dx dz)).2 (by
    intro p touch
    cases hp : (w.get p).passable with
    | false => exact False.elim (absent ⟨p,touch,hp⟩)
    | true => simp [clearAt,hp])
  simp [ledgeSupport,clear] at found

private def retreat (ok : Int → Bool) : Nat → Int → Int
  | 0, _ => 0
  | fuel+1, d =>
    if d == 0 || ok d then d else
      retreat ok fuel (if d > 0 then max 0 (d-50) else min 0 (d+50))

private theorem retreat_supported (ok : Int → Bool) (fuel : Nat) (d : Int) :
    retreat ok fuel d = 0 ∨ ok (retreat ok fuel d) = true := by
  induction fuel generalizing d with
  | zero => exact Or.inl rfl
  | succ n ih =>
    simp only [retreat]
    split
    · simpa using (show (d == 0 || ok d) = true from ‹_›)
    · apply ih

def ledgeMotion (w : World) (b : Body) (sneak : Bool) (dx dz : Int) : Int × Int :=
  if sneak && b.grounded then
    (retreat (fun x => ledgeSupport w b x 0) (dx.natAbs/50+1) dx,
     retreat (fun z => ledgeSupport w b 0 z) (dz.natAbs/50+1) dz)
  else (dx,dz)

theorem ledgeMotion_safe (w : World) (b : Body) (dx dz : Int) (ground : b.grounded = true) :
    let d := ledgeMotion w b true dx dz
    (d.1 = 0 ∨ ledgeSupport w b d.1 0 = true) ∧ (d.2 = 0 ∨ ledgeSupport w b 0 d.2 = true) := by
  simp only [ledgeMotion,ground,Bool.and_self,ite_true]
  exact ⟨retreat_supported _ _ _,retreat_supported _ _ _⟩

private def quarterSine : Array Int := #[0, 17, 35, 52, 70, 87, 105, 122, 139, 156,
  174, 191, 208, 225, 242, 259, 276, 292, 309, 326,
  342, 358, 375, 391, 407, 423, 438, 454, 469, 485,
  500, 515, 530, 545, 559, 574, 588, 602, 616, 629,
  643, 656, 669, 682, 695, 707, 719, 731, 743, 755,
  766, 777, 788, 799, 809, 819, 829, 839, 848, 857,
  866, 875, 883, 891, 899, 906, 914, 921, 927, 934,
  940, 946, 951, 956, 961, 966, 970, 974, 978, 982,
  985, 988, 990, 993, 995, 996, 998, 999, 999, 1000,
  1000]

private def sinMilli (degrees : Int) : Int :=
  let angle := (degrees%360).toNat
  let q := angle/90
  let t := angle%90
  let v := quarterSine[if q%2 == 0 then t else 90-t]?.getD 0
  if q < 2 then v else -v

def horizontal (i : Input) : Int × Int :=
  let f := max (-1) (min 1 i.forward)
  let r := max (-1) (min 1 i.strafe)
  let si := sinMilli i.yaw
  let co := sinMilli (i.yaw+90)
  let x := -si*f-co*r
  let z := co*f-si*r
  let length := Int.ofNat (x*x + z*z).toNat.sqrt
  if i.sneak then ((258*x+5000)/10000, (258*z+5000)/10000)
  else if length == 0 then (0,0) else ((86*x+length/2)/length, (86*z+length/2)/length)

def waterAt (w : World) (x y z : Int) : Bool :=
  let p : Pos := ⟨x/1000,y/1000,z/1000⟩
  y%1000 < w.waterHeightAt p

def eyeInWater (w : World) (b : Body) : Bool := waterAt w b.x b.eye.2.1 b.z

private def columns (v : Int) : List Int :=
  let left := (v-radius)/1000
  let right := (v+radius-1)/1000
  if left == right then [left] else [left,right]

private def highestWater (w : World) (b : Body) (lo hi : Int) : Option (Pos × Int) := Id.run do
  let mut best := none
  let first := lo/1000
  for row in [:((hi-1)/1000-first+1).toNat] do
    let y := first+row
    for x in columns b.x do
      for z in columns b.z do
        let p := Pos.mk x y z
        let depth := w.waterHeightAt p
        let top := 1000*y+depth
        if depth > 0 && lo < top && best.all (fun prior : Pos × Int => prior.2 < top) then
          best := some (p,top)
  return best

private def bodyWater (w : World) (b : Body) : Option Pos :=
  if waterAt w b.x b.y b.z then some b.cell else
    (highestWater w b b.y (b.y+height)).map Prod.fst

def bodyInWater (w : World) (b : Body) : Bool := (bodyWater w b).isSome

def currentAt (w : World) (p : Pos) : Int × Int :=
  let here := (w.get p).waterHeight
  if here == 0 then (0,0) else
    let drop := fun (q : Pos) =>
      let neighbor := w.get q
      if neighbor.isWater then here-neighbor.waterHeight
      else if neighbor == .air && (w.get {q with y := q.y-1}).passable then here
      else 0
    let drift := fun (a b : Pos) => max (-24) (min 24 ((drop a-drop b).tdiv 16))
    (drift {p with x := p.x+1} {p with x := p.x-1}, drift {p with z := p.z+1} {p with z := p.z-1})

private def swimmingSpeed (w : World) (cell : Pos) (vy : Int) (jump : Bool) : Int :=
  let down := match w.get cell with | .flowing _ true => 240 | _ => 0
  max (-2200) (min 3000 ((vy*4).tdiv 5 + (if jump then 660 else -110) - down))

private def swimSurface (w : World) (cell : Pos) : Option Int := Id.run do
  for i in [:3] do
    let p := {cell with y := cell.y+i}
    if !(w.get {p with y := p.y+1}).isWater then
      return some (p.y*1000+(w.get p).waterHeight)
  return none

private def clearBank (w : World) (b : Body) (surface sx sz : Int) : Bool :=
  let lip := ((surface-1)/1000+1)*1000
  [lip,lip+1000].any fun top =>
    let landing := {b with x := b.x+sx,y := top,z := b.z+sz}
    top-surface ≤ 1125 && top > b.y && (sweep w b .y (top-b.y)).y == top &&
      canOccupy w landing && supported w landing

@[irreducible] private def swimMotion (w : World) (cell : Pos) (b walked : Body) (sx sz : Int) (i : Input) : Int :=
  let speed := swimmingSpeed w cell b.vy i.jump
  if !i.jump then speed else
    match swimSurface w cell with
    | none => speed
    | some top =>
      let blocked := walked.x != b.x+sx || walked.z != b.z+sz
      if blocked && (i.forward != 0 || i.strafe != 0) && b.y ≥ top-1050 && clearBank w b top sx sz then 10000
      else
        let phase : Int := b.swimPhase%100
        let bob := (25-(phase-50).natAbs : Int)*6/5
        min speed (max (-1000) (5*(top-800+bob-b.y)))

private def launch (w : World) (b : Body) (i : Input) : Bool :=
  i.jump && !b.jumpHeld && supported w b

private def verticalSpeed (w : World) (b : Body) (i : Input) : Int :=
  max (-78000) (min 78000 ((if launch w b i then 8250 else b.vy) - 500))

def fallDamage (speed : Nat) : Nat := speed*speed / 50000000 - 3

private def impactAt (w : World) (landing : Bool) (moved : Body) (v : Int) : Nat :=
  if landing && !bodyInWater w moved then v.natAbs else 0

private theorem damageAt_wet (w : World) (landing : Bool) (moved : Body) (v : Int)
    (wet : bodyInWater w moved = true) : fallDamage (impactAt w landing moved v) = 0 := by
  simp [impactAt,wet,fallDamage]

def touchesSoulSand (w : World) (b : Body) : Bool :=
  b.y%1000 ≥ 875 && (columns b.x).any fun x =>
    (columns b.z).any fun z => w.get ⟨x,b.y/1000,z⟩ == .soulSand

def sandDrag (sand : Bool) (d : Int) : Int := if sand then (2*d).tdiv 5 else d

private def walk (w : World) (b : Body) (x z : Int) (sand : Bool) : Body :=
  let flat := sweep w (sweep w b .x x) .z z
  if !sand || !b.grounded || (flat.x == b.x+x && flat.z == b.z+z) then flat else
    let up := sweep w b .y 125
    let step := sweep w (sweep w up .x x) .z z
    if up.y == b.y+125 && step.x == b.x+x && step.z == b.z+z then sweep w step .y (-125) else flat

private theorem walk_clear (w : World) (b : Body) (x z : Int) (sand : Bool) (h : canOccupy w b = true) :
    canOccupy w (walk w b x z sand) = true := by
  unfold walk
  dsimp only
  split
  · exact sweep_clear _ _ _ _ (sweep_clear _ _ _ _ h)
  · split
    · exact sweep_clear _ _ _ _ (sweep_clear _ _ _ _ (sweep_clear _ _ _ _ (sweep_clear _ _ _ _ h)))
    · exact sweep_clear _ _ _ _ (sweep_clear _ _ _ _ h)

def step (w : World) (b : Body) (i : Input) : Result := Id.run do
  let water := bodyWater w b
  let wet := water.isSome
  let (cx,cz) := (water.map (currentAt w)).getD (0,0)
  let (dx,dz) := horizontal i
  let ix := max (-240) (min 240 b.impulseX)
  let iz := max (-240) (min 240 b.impulseZ)
  let sand := touchesSoulSand w b
  let sx := sandDrag sand (if wet then (dx+ix).tdiv 2+cx else dx+ix)
  let sz := sandDrag sand (if wet then (dz+iz).tdiv 2+cz else dz+iz)
  let (tx,tz) := ledgeMotion w b i.sneak sx sz
  let walked := walk w b tx tz sand
  let v := match water with
    | some cell => swimMotion w cell b walked sx sz i
    | none => verticalSpeed w b i
  let dy := v/50

  let entry := if !wet && v < -1500 then highestWater w walked (walked.y+dy) (walked.y+1) else none
  let travel := match entry with
    | none => dy
    | some (_,top) => max dy (min 0 (top-12-walked.y))
  let moved := sweep w walked .y travel
  let caught := entry.isSome && bodyInWater w moved
  let ground := supported w moved
  let stopped := moved.y != walked.y+travel || (v < 0 && ground)
  let result := { moved with
    vy := if stopped then 0 else if caught then max (-700) v else v
    grounded := ground
    swimPhase := if wet then (b.swimPhase+1)%100 else 0
    sneakReleaseMs := if i.sneak then 0 else min 300 (b.sneakReleaseMs+tickMillis)
    jumpHeld := i.jump
    impulseX := if walked.x == b.x+sx then (ix*(if wet then 3 else 4)).tdiv 5 else 0
    impulseZ := if walked.z == b.z+sz then (iz*(if wet then 3 else 4)).tdiv 5 else 0 }
  let impact := impactAt w (!wet && v < 0 && ground && (!supported w b || b.vy < 0)) result v
  return ⟨result, impact, fallDamage impact⟩

theorem step_clear (w : World) (b : Body) (i : Input) (h : canOccupy w b = true) :
    canOccupy w (step w b i).body = true := by
  exact sweep_clear _ _ _ _ (walk_clear _ _ _ _ _ h)

theorem step_grounded (w : World) (b : Body) (i : Input) :
    (step w b i).body.grounded = supported w (step w b i).body := rfl

theorem no_air_jump (w : World) (b : Body) (i : Input) (airborne : supported w b = false)
    (dry : bodyInWater w b = false) :
    (step w b {i with jump := true}).body.vy = (step w b {i with jump := false}).body.vy := by
  have noWater : bodyWater w b = none := by simpa [bodyInWater] using dry
  simp [step,noWater,verticalSpeed,launch,airborne,horizontal]

theorem wet_no_fall_damage (w : World) (b : Body) (i : Input) (wet : bodyInWater w b = true) :
    (step w b i).damage = 0 := by
  change (bodyWater w b).isSome = true at wet
  simp [step,wet,impactAt,fallDamage]

set_option maxHeartbeats 800000 in

theorem wet_landing_safe (w : World) (b : Body) (i : Input) (wet : bodyInWater w (step w b i).body = true) :
    (step w b i).damage = 0 := by
  exact damageAt_wet w _ _ _ wet

end Voxel.Physics
