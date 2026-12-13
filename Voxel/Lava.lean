import Voxel.LightOpacity
import Voxel.Reachability

namespace Voxel.Lava

private def write (s : Session) (edit : Pos × Block) : Session := Id.run do
  let (p,after) := edit
  let before := s.game.world.get p
  if before == after then return s
  let world := s.game.world.set p after
  if !canStand world s.player || !Physics.canOccupy world (s.body.getD (Physics.spawn s.player)) then return s

  let visible := !(before.isLavaSource && after.isLavaSource)
  return {s with
    game := {s.game with world}, liquidEditRevision := s.liquidEditRevision+1,
    groundRevision := if visible then s.groundRevision+1 else s.groundRevision,
    waterRevision := if visible then s.waterRevision+1 else s.waterRevision,
    lavaSchedule := s.lavaSchedule.map (·.notify world p),
    waterQueue := s.waterQueue.map fun q => Flow.wakeEdit q world p before after}

theorem source_surface (b : Block) (source : b.isLavaSource = true) :
    b.isLava = true ∧ b.lavaNinths = 8 ∧ b.passable = true := by
  cases b <;> simp_all [Block.isLavaSource, Block.isLava, Block.lavaNinths,
    Block.passable, Block.isLiquid]
  split at source <;> simp_all

private theorem write_safe (s : Session) (edit : Pos × Block) (h : s.WellFormed) :
    (write s edit).WellFormed := by
  rcases edit with ⟨p,b⟩
  unfold write
  dsimp only
  split
  · exact h
  split
  · exact h
  · rename_i legal
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at legal
    exact ⟨h.addressed.set _ _,by simpa using legal.1,h.slotValid,h.aimMin,h.aimMax⟩

private def quench (s : Session) (p : Pos) : Session :=
  write s (p,cooled s.game.world p (s.game.world.get p))

private def setSchedule (s : Session) (q : Schedule) : Session := {s with lavaSchedule := some q}

private theorem schedule_safe (s : Session) (q : Schedule) (h : s.WellFormed) : (setSchedule s q).WellFormed :=
  ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

private def contacts (s : Session) : Session :=
  let q := s.lavaSchedule.getD {}
  q.contacts.foldl quench (setSchedule s {q with contacts := []})

private def flowAt (s : Session) (q : Schedule) (p : Pos) (nether : Bool) : Session :=
  let slowing := needsDraw s.game.world p nether
  let (die,q) := if slowing then draw q else (0,q)
  let q := if slowing && die != 0 then {q with jobs := {q.jobs with active := q.jobs.active.wake p}} else q
  contacts ((sourceEdits s.game.world p nether die).foldl write (setSchedule s q))

private def run (nether : Bool) : Nat → Session → Session
  | 0,s => s
  | fuel+1,s => Id.run do
    let q := s.lavaSchedule.getD {}
    let some (p,rest) := q.jobs.pop | return s
    let active := p.y < 0 || p.y ≥ 128 || q.jobs.active.has p
    let q := {q with jobs := rest}
    let next := if active then flowAt s q p nether else setSchedule s q
    return run nether fuel next

private def initialized (s : Session) : Schedule :=
  match s.lavaSchedule with
  | some q => q
  | none => seed s.game.world

def tick (s : Session) (nether := false) : Session := Id.run do
  if s.health == 0 then return s
  let s := contacts (setSchedule s (initialized s))
  if s.worldTime%5 != 0 && s.worldTime%5 != 3 then return s
  let q := s.lavaSchedule.getD {}
  return run nether (min 1000 q.jobs.seen.size) (setSchedule s {q with jobs := q.jobs.nextTick})

private theorem fold_safe (f : Session → α → Session)
    (safe : ∀ s a, s.WellFormed → (f s a).WellFormed) (xs : List α) (s : Session) (h : s.WellFormed) :
    (xs.foldl f s).WellFormed := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (safe s x h)

private theorem contacts_safe (s : Session) (h : s.WellFormed) : (contacts s).WellFormed :=
  fold_safe _ (fun s _ => write_safe s _) _ _ (schedule_safe _ _ h)

private theorem flowAt_safe (s : Session) (q : Schedule) (p : Pos) (nether : Bool)
    (h : s.WellFormed) : (flowAt s q p nether).WellFormed :=
  contacts_safe _ (fold_safe _ write_safe _ _ (schedule_safe _ _ h))

private theorem run_safe (nether : Bool) (fuel : Nat) (s : Session) (h : s.WellFormed) :
    (run nether fuel s).WellFormed := by
  induction fuel generalizing s with
  | zero => exact h
  | succ n ih =>
    unfold run
    dsimp only [Id.run, pure, Bind.bind]
    split
    · apply ih
      split
      · exact flowAt_safe _ _ _ _ h
      · exact schedule_safe _ _ h
    · exact h

theorem tick_safe (s : Session) (n : Bool) (h : s.WellFormed) : (tick s n).WellFormed := by
  unfold tick
  dsimp only [Id.run,pure]
  split
  · exact h
  · split
    · exact contacts_safe _ (schedule_safe _ _ h)
    · exact run_safe _ _ _ (schedule_safe _ _ (contacts_safe _ (schedule_safe _ _ h)))

private def snowLight (s : Session) (p : Pos) (required : Nat) : Nat → Bool
  | 0 => source ≥ required
  | depth+1 =>
    if source ≥ required then true else
    let cost := max 1 (s.game.world.get p).lightOpacity
    if required+cost > 15 then false else
      (Flow.above p :: Flow.below p :: Flow.sides p).any (fun q => snowLight s q (required+cost) depth)
where
  source := match s.game.world.get p with
    | .glowstone | .lava | .lavaFlow .. => 15
    | .furnace => if (Furnaces.get s.furnaces p).burn > 0 then 13 else 0
    | _ => if s.torches.any (·.cell == p) then 14 else 0

def randomAt (nether : Bool) (s : Session) (p : Pos) : Session := Id.run do
  if s.rails.detectorActive p then
    let u := DetectorRail.recheck ⟨s.rails,s.circuit,#[]⟩ p (DetectorRail.blockClock s.worldTime) (s.carts.map (CartMotion.state s.rails))
    return {s with rails := u.rails,circuit := u.circuit,railRevision := if u.rails.detectorActive p then s.railRevision else s.railRevision+1}
  if s.game.world.snowCells.has p && snowLight s p 12 3 then return write s (p,.air)
  let lava := s.lavaSchedule.getD {}
  if lava.jobs.active.has p && (s.game.world.get p).isLava then
    let q := {lava with jobs := {lava.jobs with active := lava.jobs.active.sleep p}}
    return flowAt s q p nether
  let water := s.waterQueue.getD {}
  if water.active.has p && (s.game.world.get p).isWater then
    let water := {water with active := water.active.sleep p}
    return contacts ((Flow.waterEdits s.game.world p).foldl write {s with waterQueue := some water})
  return s

theorem randomAt_safe (n : Bool) (s : Session) (p : Pos) (h : s.WellFormed) :
    (randomAt n s p).WellFormed := by
  unfold randomAt
  dsimp only [Id.run,pure]
  split
  · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
  split
  · exact write_safe _ _ h
  split
  · exact flowAt_safe _ _ _ _ h
  split
  · exact contacts_safe _ (fold_safe _ write_safe _ _ ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩)
  · exact h

private def awakeColumn (s : Session) (c : RandomTick.Column) :=
  s.game.world.snowCells.contains c || (s.waterQueue.any (fun q => q.active.contains c)) ||
  (s.lavaSchedule.any (fun q => q.jobs.active.contains c))

private def activeColumns (s : Session) : Session → RandomTick.Column → Bool :=
  if s.rails.detectorOn.isEmpty then awakeColumn else
    let columns := Std.HashSet.ofList (s.rails.detectorOn.toList.map (fun k => RandomTick.column (Rails.pos k)))
    fun current c => columns.contains c || awakeColumn current c

private def finishSweep (result : Session × UInt32) : Session :=
  {result.1 with randomTickSeed := result.2, randomTickWarm := true}

private theorem finishSweep_safe (result : Session × UInt32) (h : result.1.WellFormed) :
    (finishSweep result).WellFormed := ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

def randomTick (s : Session) : Session := Id.run do
  if s.health == 0 || (s.worldTime%5 != 0 && s.worldTime%5 != 3) then return s
  if s.rails.detectorOn.isEmpty && s.game.world.snowCells.isEmpty && (s.waterQueue.all (·.active.isEmpty)) && (s.lavaSchedule.all (·.jobs.active.isEmpty)) then
    return finishSweep (s,RandomTick.skipEmptyTick s.randomTickSeed)
  return finishSweep <| RandomTick.sweep (randomAt s.game.world.generator.isNether) (activeColumns s)
    (RandomTick.columns s.player s.randomTickWarm) s.randomTickSeed s

theorem randomTick_safe (s : Session) (h : s.WellFormed) : (randomTick s).WellFormed := by
  unfold randomTick
  dsimp only [Id.run,pure]
  split
  · exact h
  · split
    · exact finishSweep_safe _ h
    · apply finishSweep_safe
      exact RandomTick.sweep_preserves Session.WellFormed (randomAt s.game.world.generator.isNether)
          (activeColumns s) (randomAt_safe _) (RandomTick.columns s.player s.randomTickWarm) s.randomTickSeed s h

end Voxel.Lava
