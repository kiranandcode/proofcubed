import Voxel.World

namespace Voxel.Flow

def sides (p : Pos) : List Pos :=
  [{p with x := p.x+1},{p with x := p.x-1},{p with z := p.z+1},{p with z := p.z-1}]

def above (p : Pos) : Pos := {p with y := p.y+1}
def below (p : Pos) : Pos := {p with y := p.y-1}

abbrev Key := Int × Int × Int
def key (p : Pos) : Key := (p.x,p.y,p.z)

private def affected (p : Pos) : List Pos := p :: below p :: above p :: sides p ++ sides (above p)

private def waterSpace (b : Block) : Bool := b == .air || b.isWater || b.isSnow

def routeOpen (b : Block) : Bool := waterSpace b && b != .water

private def sideLevel (w : World) (p : Pos) : Nat :=
  match w.get p with
  | .water => if w.get (below p) == .air || (w.get (below p)).isSnow then 8 else 1
  | .flowing n falling =>
    if waterSpace (w.get (below p)) then 8 else if falling then 1 else n.val+1
  | _ => 8

private def search (openSide openFloor : Block → Bool) (w : World) (depth : Nat) (front : List Pos) (seen : Std.HashSet Key) :
    Nat → Nat
  | 0 => if front.any (fun p => openFloor (w.get (below p))) then depth else 8
  | fuel+1 => Id.run do
    if front.isEmpty then return 8
    if front.any (fun p => openFloor (w.get (below p))) then return depth
    let mut visited := seen
    let mut next := []
    for p in front do
      for n in sides p do
        if !visited.contains (key n) then
          visited := visited.insert (key n)
          if openSide (w.get n) then next := n :: next
    return search openSide openFloor w (depth+1) next visited fuel

def lowestExits (costs : List (Pos × Nat)) : List Pos :=
  (costs.filter (fun entry => costs.all (fun other => entry.2 ≤ other.2))).map Prod.fst

theorem mem_lowestExits (p : Pos) (costs : List (Pos × Nat)) :
    p ∈ lowestExits costs ↔ ∃ cost, (p,cost) ∈ costs ∧ ∀ e ∈ costs, cost ≤ e.2 := by
  simp only [lowestExits, List.mem_map, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨q,n⟩,⟨mem,least⟩,rfl⟩
    exact ⟨n,mem,least⟩
  · rintro ⟨n,mem,least⟩
    exact ⟨(p,n),⟨mem,least⟩,rfl⟩

def rankedExits (openSide openFloor : Block → Bool) (w : World) (p : Pos) : List Pos := Id.run do
  let candidates := (sides p).filter (fun n => openSide (w.get n))
  if candidates.length ≤ 1 then return candidates
  let immediate := candidates.filter (fun n => openFloor (w.get (below n)))
  if !immediate.isEmpty then return immediate
  let costs := candidates.map fun n =>
    (n, search openSide openFloor w 1 [n] ((∅ : Std.HashSet Key).insert (key p) |>.insert (key n)) 4)
  return lowestExits costs

def exits (w : World) (p : Pos) : List Pos :=
  if sideLevel w p ≥ 8 then [] else rankedExits routeOpen waterSpace w p

theorem exits_of_no_supply (w : World) (p : Pos) (h : 8 ≤ sideLevel w p) :
    exits w p = [] := by simp [exits, h]

private def supply (w : World) (fromCell toCell : Pos) (best : Nat) : Nat :=
  let level := sideLevel w fromCell
  if level < best && (exits w fromCell).contains toCell then level else best

private def supplied (w : World) (p : Pos) : Block := Id.run do
  let old := w.get p
  if !waterSpace old || old == .water then return old
  let floor := w.get (below p)
  let ns := sides p
  if !waterSpace floor && (ns.countP (fun q => w.get q == .water)) ≥ 2 then
    return .water
  match w.get (above p) with
  | .water => return .flowing 0 true
  | .flowing n _ => return .flowing n true
  | _ => pure ()
  let n := ns.foldl (fun best q => supply w q p best) 8
  if h : n < 8 then return .flowing ⟨n,h⟩ false
  return if old.isSnow then old else .air

def desired (w : World) (p : Pos) : Block :=
  let next := supplied w p
  match next, w.get (above p) with
  | .flowing _ true, .flowing .. =>
    let old := w.get p
    if (old == .air || old == .flowing 7 false) && supplied w (above p) == .air then
      .flowing 7 false
    else next
  | _, _ => next

private def waterMeta : Block → Option Nat
  | .water => some 0
  | .flowing n f => some (n.val + if f then 8 else 0)
  | _ => none

private def fromWaterMeta (n : Nat) : Block :=
  if n == 0 then .water else .flowing ⟨n%8,Nat.mod_lt _ (by decide)⟩ (n ≥ 8)

def waterEdits (w : World) (p : Pos) : List (Pos × Block) := Id.run do
  let some old := waterMeta (w.get p) | return []
  let floor := w.get (below p)
  let neighbours := (sides p).filterMap fun q => waterMeta (w.get q)
  let horizontal := (neighbours.map fun n => if n ≥ 8 then 0 else n).min?
  let level := if old == 0 || (neighbours.count 0 ≥ 2 && !floor.passable) then some 0
    else if let some n := waterMeta (w.get (above p)) then some (8+n%8)
    else horizontal.bind fun n => if n < 7 then some (n+1) else none
  let center := level.map fromWaterMeta |>.getD .air
  let changes := if center == w.get p then [] else [(p,center)]
  if floor == .air || floor.isSnow then
    return changes ++ [(below p,fromWaterMeta (level.map (fun n => 8+n%8) |>.getD 7))]
  let some n := level | return changes
  if n != 0 && floor.passable then return changes
  let step := if n ≥ 8 then 1 else n+1
  if step ≥ 8 then return changes
  let w := if changes.isEmpty then w else w.set p center
  let exits := rankedExits routeOpen waterSpace w p
  return changes ++ (exits.filter fun q => w.get q == .air || (w.get q).isSnow).map (fun q => (q,fromWaterMeta step))

def waterDelay : Nat := 5

structure Queue where
  front : List Pos := []
  back : List Pos := []
  seen : Std.HashMap Key Nat := ∅
  clock : Nat := 0
  timed : Bool := false
  active : RandomTick.Active := ∅
  deriving Inhabited

def Queue.offerAt (q : Queue) (p : Pos) (due : Nat) : Queue :=
  if q.seen.contains (key p) then q else
    {q with back := p :: q.back, seen := q.seen.insert (key p) due}

def Queue.offer (q : Queue) (p : Pos) : Queue := q.offerAt p (q.clock+waterDelay)

def Queue.toArray (q : Queue) : Array Pos := (q.front ++ q.back.reverse).toArray

def Queue.delays (q : Queue) : Array Nat :=
  q.toArray.map fun p => q.seen.getD (key p) q.clock - q.clock

def Queue.ofArray (points : Array Pos) : Queue := points.foldl Queue.offer {}

def Queue.restore (points : Array Pos) (delays : Option (Array Nat))
    (active : Option (Array Pos) := none) : Queue :=
  let q := match delays with
  | none => ofArray points
  | some waits => (points.zip waits).foldl (fun q (p,delay) => q.offerAt p delay) {}

  {q with active := (active.getD points).foldl RandomTick.Active.wake ∅}

private def Queue.normalize (q : Queue) : Queue :=
  if q.front.isEmpty then {q with front := q.back.reverse, back := []} else q

def Queue.pop (q : Queue) : Option (Pos × Queue) := do
  let ready := q.normalize
  let p :: tail := ready.front | none
  guard (!q.timed || q.seen.getD (key p) q.clock ≤ q.clock)
  return (p,{ready with front := tail, seen := ready.seen.erase (key p), active := ready.active.sleep p})

theorem Queue.offer_deadline (q : Queue) (p : Pos) (fresh : q.seen.contains (key p) = false) :
    (q.offer p).seen[key p]? = some (q.clock+waterDelay) := by simp [offer,offerAt,fresh]

def Queue.nextTick (q : Queue) : Queue := {q.normalize with clock := q.clock+1, timed := true}

def wakeEdit (q : Queue) (w : World) (p : Pos) (before after : Block) : Queue := Id.run do
  let nearby := p :: below p :: above p :: sides p
  let active := nearby.foldl (fun a site => if (w.get site).isWater then a.wake site else a.sleep site) q.active
  let mut q := (affected p).foldl Queue.offer {q with active}
  if routeOpen before == routeOpen after && before.passable == after.passable then return q
  for origin in [p,above p] do
    for ix in [:11] do
      let dx : Int := (ix : Int) - 5
      let r := 5 - dx.natAbs
      for iz in [:2*r+1] do
        let a : Pos := ⟨origin.x+dx,origin.y,origin.z + (iz : Int) - (r : Int)⟩
        if (w.get a).isWater then
          for n in sides a do
            if routeOpen (w.get n) then q := q.offer n
  return q

private def seedSourceChunk (w : World) (q : Queue) (k : ChunkKey) : Queue := Id.run do
  let mut q := q
  let x := 16*k.1
  let y := 16*k.2.1
  let z := 16*k.2.2
  for i in [:16] do
    for j in [:16] do
      let a : Int := i
      let b : Int := j
      let faces : List Pos := [⟨x-1,y+a,z+b⟩, ⟨x+16,y+a,z+b⟩,
                               ⟨x+a,y+b,z-1⟩, ⟨x+a,y+b,z+16⟩, ⟨x+a,y-1,z+b⟩]
      for n in faces do
        if w.get n == .air then q := q.offer n
  return q

def seed (w : World) : Queue := Id.run do
  let mut q : Queue := {}
  for (k,c) in w.chunks do
    if c.size == 4096 && c.all (fun _ b => b == .water) then
      q := seedSourceChunk w q k
      continue
    for (i,b) in c do
      if b.isWater then
        let p : Pos := ⟨16*k.1+i%16,16*k.2.1+i/16%16,16*k.2.2+i/256⟩

        if b != .water || (below p :: sides p).any (fun n => w.get n == .air) then
          q := {(q.offer p) with active := q.active.wake p}
        for n in below p :: sides p do
          if w.get n == .air then q := q.offer n
  return q

structure Batch where
  world : World
  queue : Queue
  changes : Nat := 0
  writes : List Pos := []

private def nextWrite (w : World) (p : Pos) : Pos × Block :=
  let after := desired w p
  if after == .air && (w.get p).isWater && w.get (below p) == .air then
    (below p, .flowing 7 false)
  else (p,after)

private def relax (s : Batch) (p : Pos) : Batch :=
  let (target,after) := nextWrite s.world p
  let before := s.world.get target
  if before.passable && !before.isLava && before != .water && after.passable && before != after then
    let world := s.world.set target after
    ⟨world, wakeEdit s.queue world target before after, s.changes+1, target :: s.writes⟩
  else s

def run : Nat → Batch → Batch
  | 0,s => s
  | n+1,s =>
    match s.queue.pop with
    | none => s
    | some (p,q) => run n (relax {s with queue := q} p)

theorem run_waits (s : Batch) (n : Nat) (p : Pos) (tail : List Pos)
    (timed : s.queue.timed = true) (head : s.queue.normalize.front = p :: tail)
    (early : s.queue.clock < s.queue.seen.getD (key p) s.queue.clock) : run n s = s := by
  have stopped : s.queue.pop = none := by
    simp [Queue.pop, head, timed, Nat.not_le.mpr early, guard]
  cases n <;> simp [run,stopped]

def advance (s : Batch) (limit : Nat := 48) : Batch :=
  run (min limit s.queue.seen.size) s

private theorem relax_passable (s : Batch) (p q : Pos) :
    ((relax s p).world.get q).passable = (s.world.get q).passable := by
  rcases hwrite : nextWrite s.world p with ⟨target,after⟩
  simp only [relax, hwrite]
  split
  · rename_i h
    by_cases eq : target = q
    · subst q
      simp_all
    · rw [World.get_set_of_ne _ _ _ _ eq]
  · rfl

theorem run_passable (n : Nat) (s : Batch) (q : Pos) :
    ((run n s).world.get q).passable = (s.world.get q).passable := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold run
    split
    · rfl
    · exact (ih _).trans (relax_passable _ _ _)

theorem run_fixed (n : Nat) (s : Batch) (q : Pos)
    (fixed : (s.world.get q).passable = false ∨ s.world.get q = .water) :
    (run n s).world.get q = s.world.get q := by
  have frame (s : Batch) (p : Pos) (f : (s.world.get q).passable = false ∨ s.world.get q = .water) :
      (relax s p).world.get q = s.world.get q := by
    rcases hwrite : nextWrite s.world p with ⟨target,after⟩
    simp only [relax, hwrite]
    split
    · by_cases eq : target = q
      · subst target; rcases f with h|h <;> simp_all
      · exact World.get_set_of_ne _ _ _ _ eq
    · rfl
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold run
    split
    · rfl
    · rename_i p rest _
      have kept := frame {s with queue := rest} p fixed
      rw [ih _ (by rw [kept]; exact fixed),kept]

theorem run_bound (n : Nat) (s : Batch) : (run n s).changes ≤ s.changes+n := by
  have one (s : Batch) (p : Pos) : (relax s p).changes ≤ s.changes+1 := by
    rcases hwrite : nextWrite s.world p with ⟨target,after⟩
    simp only [relax, hwrite]
    split <;> simp
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    unfold run
    split
    · omega
    · rename_i p rest _
      have a := ih (relax {s with queue := rest} p)
      have b := one {s with queue := rest} p
      dsimp only at b
      omega

theorem run_closed (P : World → Prop)
    (set : ∀ w p b, P w → P (w.set p b)) (n : Nat) (s : Batch) (initial : P s.world) :
    P (run n s).world := by
  induction n generalizing s with
  | zero => exact initial
  | succ n ih =>
    unfold run
    split
    · exact initial
    · apply ih
      rename_i p q _
      rcases hwrite : nextWrite s.world p with ⟨target,after⟩
      simp only [relax, hwrite]
      split
      · exact set _ _ _ initial
      · exact initial

end Voxel.Flow
