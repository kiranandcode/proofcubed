import Voxel.Rails
import Voxel.JavaRandom

namespace Voxel.GrazerWander

def weight (read : Pos → Block) (light : Pos → Nat) (p : Pos) : Nat :=
  if read {p with y := p.y-1} == .grass then 16 else min 15 (light p)

def candidate (p : Pos) : StateM JavaRandom.RNG Pos := do
  let x ← JavaRandom.bounded 13
  let y ← JavaRandom.bounded 7
  let z ← JavaRandom.bounded 13
  return ⟨p.x+(x:Int)-6,p.y+(y:Int)-3,p.z+(z:Int)-6⟩

def best (score : Pos → Nat) (current : Pos) (value : Nat) : List Pos → Pos
  | [] => current
  | p::ps =>
    if value ≥ 16 then current else
      let n := score p
      if n > value then best score p n ps else best score current value ps

theorem best_spec (score : Pos → Nat) (bounded : ∀ p, score p ≤ 16)
    (first : Pos) (rest : List Pos) :
    best score first (score first) rest ∈ first::rest ∧
    ∀ q ∈ first::rest, score q ≤ score (best score first (score first) rest) := by
  induction rest generalizing first with
  | nil => simp [best]
  | cons p ps ih =>
    simp only [best]
    split
    · rename_i top
      exact ⟨by simp,fun q _ => Nat.le_trans (bounded q) top⟩
    · split
      · rename_i better
        obtain ⟨mem,upper⟩ := ih p
        refine ⟨List.mem_cons_of_mem _ mem,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.le_trans (Nat.le_of_lt better) (upper p (by simp))
        · exact upper q hq
      · rename_i lower
        obtain ⟨mem,upper⟩ := ih first
        refine ⟨?_,?_⟩
        · rcases List.mem_cons.mp mem with eq | h
          · exact List.mem_cons.mpr (.inl eq)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact upper _ (by simp)
          rcases List.mem_cons.mp hq with rfl | hq
          · exact Nat.le_trans (by omega) (upper first (by simp))
          · exact upper q (List.mem_cons_of_mem _ hq)

opaque candidates (p : Pos) : StateM JavaRandom.RNG (Pos × List Pos) := do
  let first ← candidate p
  return (first,← (List.range 9).mapM fun _ => candidate p)

def chooseTarget (p : Pos) (score : Pos → Nat) : StateM JavaRandom.RNG Pos := fun seed =>
  let sample := candidates p seed
  (best score sample.1.1 (score sample.1.1) sample.1.2,sample.2)

theorem chooseTarget_spec (p : Pos) (read : Pos → Block) (light : Pos → Nat) (seed : Nat) :
    let picked := (chooseTarget p (weight read light) seed).1
    let sample := (candidates p seed).1
    picked ∈ sample.1 :: sample.2 ∧
    ∀ q ∈ sample.1 :: sample.2, weight read light q ≤ weight read light picked := by
  have bound (q : Pos) : weight read light q ≤ 16 := by
    unfold weight
    split <;> omega
  exact best_spec (weight read light) bound (candidates p seed).1.1 (candidates p seed).1.2

def requestsPath (following : Bool) : StateM JavaRandom.RNG Bool := do
  if !following then
    if (← JavaRandom.bounded 80) == 0 then return true
  return (← JavaRandom.bounded 80) == 0

abbrev ColumnAt := Int → Int → Int → Block
private def space (col : Int → Block) (y : Int) (tall : Bool) : Bool :=
  col y == .air && (!tall || col (y+1) == .air)

private def neighbor (col : Int → Block) (tall stepUp : Bool) (p : Pos) : Option Pos := Id.run do
  let mut q := p
  if !space col q.y tall then
    if !stepUp || !space col (q.y+1) tall then return none
    q := {q with y := q.y+1}

  for _ in [:4] do
    if q.y ≤ 0 then return some q
    if !space col (q.y-1) tall then
      return if (col (q.y-1)).isLava then none else some q
    if q.y == 1 then return some q
    q := {q with y := q.y-1}
  return none

private def squared (p q : Pos) : Nat :=
  ((p.x-q.x)^2+(p.y-q.y)^2+(p.z-q.z)^2).toNat

private def distance (p q : Pos) : Float32 := (squared p q).toFloat.toFloat32.sqrt

private structure Node where
  pos : Pos
  cost : Float32
  priority : Float32
  trail : List Pos
  deriving Inhabited

private def rise (openNodes : Array Node) (index : Nat) : Array Node := Id.run do
  let mut a := openNodes
  let mut i := index
  let entry := a[i]!
  for _ in [:a.size] do
    if i == 0 then break
    let parent := (i-1)/2
    if !(entry.priority < a[parent]!.priority) then break
    a := a.set! i a[parent]!
    i := parent
  return a.set! i entry

private def removeMin (old : Array Node) : Array Node := Id.run do
  let mut a := old.pop
  if a.isEmpty then return a
  let entry := old.back!
  let mut i := 0
  for _ in [:a.size] do
    let left := 2*i+1
    if left ≥ a.size then break
    let right := left+1
    let child := if right < a.size && !(a[left]!.priority < a[right]!.priority) then right else left
    if !(a[child]!.priority < entry.priority) then break
    a := a.set! i a[child]!
    i := child
  return a.set! i entry

def route (columns : ColumnAt) (tall : Bool) (origin goal : Pos) : List Pos := Id.run do
  let start : Node := ⟨origin,0,distance origin goal,[origin]⟩
  let mut frontier := #[start]
  let mut seen : Std.HashSet (Int × Int × Int) := ∅
  let mut nearest := start
  for _ in [:19^3+1] do
    if frontier.isEmpty then break
    let cur := frontier[0]!
    frontier := removeMin frontier
    let p := cur.pos
    if p == goal then return cur.trail.reverse
    if squared p goal < squared nearest.pos goal then nearest := cur
    seen := seen.insert (p.x,p.y,p.z)
    let up := space (columns p.x p.z) (p.y+1) tall
    for (dx,dz) in ([(0,1),(-1,0),(1,0),(0,-1)] : List (Int × Int)) do
      let x := p.x+dx; let z := p.z+dz
      let some q := neighbor (columns x z) tall up ⟨x,p.y,z⟩ | continue
      if seen.contains (q.x,q.y,q.z) || squared q goal ≥ 100 then continue
      let g := cur.cost + distance p q
      let node : Node := ⟨q,g,g+distance q goal,q::cur.trail⟩
      if let some i := frontier.findIdx? (·.pos == q) then
        if g < frontier[i]!.cost then frontier := rise (frontier.set! i node) i
      else frontier := rise (frontier.push node) frontier.size
  return if nearest.pos == origin then [] else nearest.trail.reverse

def remaining (path : List Pos) (x z : Int) : List Pos :=
  path.dropWhile fun q =>
    let dx := q.x*1000+500-x
    let dz := q.z*1000+500-z
    dx*dx+dz*dz < 1800^2

end Voxel.GrazerWander

namespace Voxel.GrazerWander
open Lean

structure Brain where
  seed : Nat
  path : List Pos := []
  lookTicks : Nat := 0
  idleTurn : Int := 0
  yawMilli : Int := 0
  vx : Int := 0
  vz : Int := 0
  deriving Repr, BEq, Inhabited, ToJson, FromJson

structure Action where
  brain : Brain
  walk : Bool := false
  jump : Bool := false

  faced : Bool := false
  deriving Inhabited

private def angleMilli (dx dz : Int) : Int :=
  let a := Float.atan2 dz.toInt64.toFloat dx.toInt64.toFloat * 180 / 3.1415927410125732 - 90
  (a*1000).round.toInt64.toInt

private def limitTurn (yaw target limit : Int) :=
  yaw + max (-limit) (min limit ((target-yaw+180000)%360000-180000))

private def chance (limit : Nat) : StateM JavaRandom.RNG Bool := do
  return (← JavaRandom.bits 24) < limit

private def spin : StateM JavaRandom.RNG Int := do
  let word ← JavaRandom.bits 24
  return ((word:Int)*20000).tdiv 16777216 - 10000

def decide (routeTo : Pos → List Pos) (score : Pos → Nat) (x y z : Int) (player : Pos)
    (wet : Bool) (s : Brain) : Action := Id.run do
  let origin : Pos := ⟨x/1000,y/1000,z/1000⟩
  let action : StateM JavaRandom.RNG Action := do
    let mut path := s.path
    if ← requestsPath (!path.isEmpty) then
      path := routeTo (← chooseTarget origin score)
    let mut follow := !path.isEmpty
    if follow then follow := (← JavaRandom.bounded 100) != 0
    if !follow then
      let dx := player.x-x; let dz := player.z-z

      let gap := fun (a b : Int) => a.toInt64.toFloat/1000 - b.toInt64.toFloat/1000
      let d2 := gap player.x x * gap player.x x + gap player.y y * gap player.y y + gap player.z z * gap player.z z
      let near := d2 ≤ 64
      let found := d2 < 64
      let mut gaze := s.lookTicks
      let mut twist := s.idleTurn
      if ← chance 335545 then
        if found then gaze := 11+(← JavaRandom.bounded 20) else twist ← spin
      let mut yaw := s.yawMilli
      let faced := gaze > 0
      if gaze > 0 then
        yaw := limitTurn yaw (angleMilli dx dz) 10000
        gaze := if near then gaze-1 else 0
      else
        if ← chance 838861 then twist ← spin
        yaw := yaw+twist
      let jump ← if wet then chance 13421773 else pure false
      return {brain := {s with path := [],lookTicks := gaze,idleTurn := twist,yawMilli := yaw},jump,faced}
    let rest := remaining path x z
    let swim ← chance 13421773
    if let q::_ := rest then
      let yaw := limitTurn s.yawMilli (angleMilli (q.x*1000+500-x) (q.z*1000+500-z)) 30000
      return ⟨{s with path := rest,yawMilli := yaw},true,q.y > (y+500)/1000 || wet && swim,false⟩
    return ⟨{s with path := []},false,wet && swim,false⟩
  let (a,seed) := action s.seed
  return {a with brain := {a.brain with seed}}

def motion (ground : Bool) (a : Action) : Int × Int :=
  let yaw := a.brain.yawMilli.toInt64.toFloat.toFloat32/1000
  let radians := yaw * 3.1415927 / 180
  let index := ((radians * 10430.378).toInt32.toInt % 65536).toNat
  let sin := fun j : Nat => (j.toFloat*6.283185307179586/65536).sin
  let impulse := if !a.walk then 0 else if ground then 68600 else 13720
  (a.brain.vx + (-sin index*impulse).round.toInt64.toInt,
   a.brain.vz + (sin ((index+16384)%65536)*impulse).round.toInt64.toInt)

end Voxel.GrazerWander
