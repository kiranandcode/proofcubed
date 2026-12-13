import Voxel.Reachability
import Voxel.Workbench

namespace Voxel.Portals

def cell (f : PortalFrame) (u y : Int) : Pos :=
  ⟨f.base.x+(if f.alongX then u else 0),f.base.y+y,f.base.z+(if f.alongX then 0 else u)⟩

private def opening (f : PortalFrame) : List Pos :=
  ([0,1,2] : List Int).flatMap fun y => [cell f 0 y,cell f 1 y]

private def rim (f : PortalFrame) : List Pos :=
  [cell f 0 (-1),cell f 1 (-1),cell f 0 3,cell f 1 3] ++
    ([0,1,2] : List Int).flatMap fun y => [cell f (-1) y,cell f 2 y]

def intact (w : World) (f : PortalFrame) : Bool :=
  (rim f).all (fun p => w.get p == .obsidian) && (opening f).all (fun p => w.get p == .air)

private def vacant (s : Session) (p : Pos) : Bool :=
  let soil := {p with y := p.y-1}
  !s.rails.has p && !s.hasTorch p && (s.circuit.at? soil).isNone &&
    !s.crops.any (·.1 == soil) && !s.saplings.any (·.1 == soil)

def findFrame (s : Session) (lit : Pos) : Option PortalFrame := do
  for axis in [true,false] do
    for y in [0,1,2] do for u in [0,1] do
      let f : PortalFrame := ⟨cell ⟨lit,axis⟩ (-u) (-y),axis⟩
      if intact s.game.world f && (opening f).all (vacant s) then return f
  none

def ignite (s : Session) (hit adjacent : Pos) : Session := Id.run do
  if s.health == 0 || (Workbench.hotbarStack s).name != "overworld:flint_and_steel" ||
     !s.inReach hit || (hit.x-adjacent.x).natAbs+(hit.y-adjacent.y).natAbs+(hit.z-adjacent.z).natAbs != 1 then return s
  let some f := findFrame s adjacent | return s
  if s.portals.contains f then return s
  let used := Workbench.wearPick s
  return {used with portals := s.portals.push f,groundRevision := s.groundRevision+1,message := "Nether portal lit."}

def capture (s : Session) : DimensionLayer :=
  {generator := s.game.world.generator, betaStill := some s.game.world.betaStill.toArray, edits := s.save.edits, spawnPoint := s.spawnPoint, portals := s.portals,
   oreVeinsReady := s.oreVeinsReady, torches := s.torches,circuitParts := s.circuit.parts,rails := {s.rails with detectorTicks := #[]},
   ranged := s.ranged,carts := s.carts,boats := s.boats,pigs := s.pigs,residentSerial := s.residentSerial,residents := s.residents,cages := s.cages,spider := s.spider,cows := s.cows,sheep := some s.sheep,creatures := s.creatures,
   deathPoses := s.deathPoses,drops := s.drops,chests := s.chests,furnaces := s.furnaces,crops := s.crops,
   leafDecay := some s.game.world.leafDecay.toArray,saplings := s.saplings,saplingSpecies := some s.saplingSpecies,farmland := s.farmland,farmTime := s.farmTime,clearedGrass := s.clearedGrass,
   lavaPending := s.lavaSchedule.map Lava.Schedule.snapshot,
   randomTickWarm := s.randomTickWarm, randomTickSeed := s.randomTickSeed,waterActive := s.waterQueue.map (·.active.points),
   waterPending := s.waterQueue.map Flow.Queue.toArray,waterDelays := s.waterQueue.map Flow.Queue.delays}

private def worldFor (l : DimensionLayer) : World :=
  let w := l.edits.foldl (fun w (p,b) => w.set p b) (World.generated l.generator)
  {w with leafDecay := .ofList (l.leafDecay.getD #[]).toList, betaStill := .ofList (l.betaStill.getD #[]).toList}

private theorem replay_safe (xs : List (Pos × Block)) (w : World) (h : w.WellAddressed) :
    (xs.foldl (fun w (p,b) => w.set p b) w).WellAddressed := by
  induction xs generalizing w with
  | nil => exact h
  | cons x xs ih => exact ih _ (h.set x.1 x.2)

private theorem worldFor_safe (l : DimensionLayer) : (worldFor l).WellAddressed := by
  change (l.edits.foldl (fun w (p,b) => w.set p b) (World.generated l.generator)).WellAddressed
  rw [← Array.foldl_toList]
  apply replay_safe
  intro k c hc
  simp [World.generated] at hc

abbrev inNether := Generator.isNether

def target (g : Generator) (p : Pos) : Pos :=
  if inNether g then ⟨p.x*8,p.y,p.z*8⟩ else ⟨p.x/8,p.y,p.z/8⟩

private def alternate (g : Generator) := match g with
  | .legacy => Generator.netherDeposits 0 | .overworld n => .netherDeposits n
  | .nether n | .netherDeposits n => .overworld n

private def other (s : Session) : DimensionLayer :=
  match s.otherDimension with
  | some layer => layer
  | none =>
    let g := alternate s.game.world.generator
    {generator := g, randomTickSeed := RandomTick.next s.randomTickSeed, spawnPoint := World.spawnFor g}

private def mount (s : Session) (l : DimensionLayer) (w : World) (p : Pos) (frames : Array PortalFrame) : Session :=
  {s with
   game := {s.game with world := w},dungeonAnchor := none,hook := none,otherDimension := some (capture s),portals := frames,
   player := p,body := some (Physics.spawn p),spawnPoint := l.spawnPoint,oreVeinsReady := l.oreVeinsReady,
   torches := l.torches,circuit := DetectorRail.syncPower l.rails (Redstone.compile l.circuitParts),rails := {l.rails with detectorTicks := #[]},carts := l.carts,boats := l.boats,
   ranged := l.ranged,pigs := l.pigs,residentSerial := l.residentSerial,residents := l.residents,cages := DungeonActors.restoreCages l.cages l.edits l.generator,spider := l.spider,cows := l.cows,sheep := l.sheep.getD {},creatures := l.creatures,deathPoses := l.deathPoses,drops := l.drops,
   chests := l.chests,furnaces := l.furnaces,crops := l.crops,saplings := l.saplings,
   saplingSpecies := (l.saplingSpecies.getD #[]).filter (fun e => l.saplings.any (·.1 == e.1)),farmland := l.farmland,
   farmTime := l.farmTime,clearedGrass := l.clearedGrass,lavaSchedule := l.lavaPending.map Lava.Snapshot.restore, waterQueue := l.waterPending.map (fun ps => Flow.Queue.restore ps l.waterDelays l.waterActive),randomTickWarm := l.randomTickWarm, randomTickSeed := l.randomTickSeed,
   railOrigin := none,ridingCart := none,ridingBoat := none,openBench := none,openCart := none, openChest := none, chestOwners := none,openFurnace := none,
   railChecked := none,railRevision := s.railRevision+1,groundRevision := s.groundRevision+1,waterRevision := s.waterRevision+1,
   portalTicks := 0,portalLocked := true,message := if inNether w.generator then "Entered the Nether." else "Returned to the Overworld."}

private def distance (p q : Pos) : Nat :=
  (p.x-q.x).natAbs^2+(p.y-q.y).natAbs^2+(p.z-q.z).natAbs^2

private def nearest (w : World) (frames : Array PortalFrame) (to : Pos) : Option PortalFrame :=
  frames.foldl (init := none) fun best f =>
    if intact w f && (to.x-f.base.x).natAbs ≤ 128 && (to.z-f.base.z).natAbs ≤ 128 &&
        best.all (fun old => distance to f.base < distance to old.base) then some f else best

private def siteEdits (f : PortalFrame) : List (Pos × Block) :=
  let near := fun p (d : Int) => if f.alongX then {p with z := p.z+d} else {p with x := p.x+d}
  let border := rim f ++ [cell f (-1) (-1),cell f 2 (-1),cell f (-1) 3,cell f 2 3]
  border.map (·,.obsidian) ++ (opening f).map (·,.air) ++
    ([-1,1] : List Int).flatMap fun side =>
      ([0,1] : List Int).flatMap fun u =>
        [(near (cell f u (-1)) side,.obsidian),(near (cell f u 0) side,.air),(near (cell f u 1) side,.air)]

private def selectSite (l : DimensionLayer) (w : World) (to : Pos) (axis : Bool) : Option PortalFrame := do
  for radius in [:9] do for dx in [:2*radius+1] do for dz in [:2*radius+1] do
    let x := to.x+(dx : Int)-radius
    let z := to.z+(dz : Int)-radius
    if max (x-to.x).natAbs (z-to.z).natAbs != radius then continue
    let y := w.surfaceHeight x z+1
    let f : PortalFrame := ⟨⟨x,y,z⟩,axis⟩
    if (siteEdits f).all (fun (p,b) =>
      let old := w.get p
      old == b || (old != .bedrock && (w.chunks[p.chunk]?.bind (·[p.offset]?)).isNone)) &&
      (siteEdits f).all (fun (p,_) =>
        !l.rails.has p && !l.torches.any (·.cell == p) && !l.circuitParts.any (fun (q,_) => q == {p with y := p.y-1}) &&
        !l.crops.any (fun e => e.1 == {p with y := p.y-1}) && !l.saplings.any (fun e => e.1 == {p with y := p.y-1})) then return f
  none

private def enter (s : Session) (l : DimensionLayer) (w : World) (p : Pos) (frames : Array PortalFrame) : Session :=
  if canStand w p && Physics.canOccupy w (Physics.spawn p) then mount s l w p frames else s

private theorem enter_safe (s : Session) (l : DimensionLayer) (w : World) (p : Pos) (fs : Array PortalFrame)
    (sw : s.WellFormed) (hw : w.WellAddressed) : (enter s l w p fs).WellFormed := by
  unfold enter
  split
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    exact ⟨hw,ok.1,sw.slotValid,sw.aimMin,sw.aimMax⟩
  · exact sw

private def destination (s : Session) : Pos :=
  let body := s.body.getD (Physics.spawn s.player)
  if inNether s.game.world.generator then
    ⟨body.x*8/1000,body.y/1000,body.z*8/1000⟩ else target s.game.world.generator body.cell

def travel (s : Session) (fromFrame : PortalFrame) : Session := Id.run do
  let l := other s
  let w := worldFor l
  let to := destination s
  if let some f := nearest w l.portals to then return enter s l w f.base l.portals
  let some f := selectSite l w to fromFrame.alongX | return s
  let built := (siteEdits f).foldl (fun a (p,b) => a.set p b) w
  return enter s l built f.base (l.portals.push f)

theorem travel_safe (s : Session) (f : PortalFrame) (h : s.WellFormed) : (travel s f).WellFormed := by
  simp only [travel,Id.run,pure]
  split
  · exact enter_safe _ _ _ _ _ h (worldFor_safe _)
  · split
    · exact enter_safe _ _ _ _ _ h (replay_safe _ _ (worldFor_safe _))
    · exact h

private def touching (b : Physics.Body) (f : PortalFrame) : Bool :=
  let bx := b.x-f.base.x*1000
  let bz := b.z-f.base.z*1000
  let (across,perp) := if f.alongX then (bx,bz) else (bz,bx)
  across > -Physics.radius && across < 2000+Physics.radius && (perp-500).natAbs < Physics.radius+125 &&
    b.y < f.base.y*1000+3000 && b.y+Physics.height > f.base.y*1000

def tick (s : Session) : Session :=
  let frames := s.portals.filter (intact s.game.world)
  let s := {s with portals := frames}
  let f := frames.find? (touching (s.body.getD (Physics.spawn s.player)))
  match f with
  | none => {s with portalTicks := s.portalTicks-4,portalLocked := false}
  | some frame =>
    if s.health == 0 || s.portalLocked || s.ridingBoat.isSome || s.ridingCart.isSome then s
    else if s.portalTicks+1 < portalChargeSteps then {s with portalTicks := s.portalTicks+1}
    else travel {s with portalTicks := 0} frame

theorem tick_safe (s : Session) (h : s.WellFormed) : (tick s).WellFormed := by
  unfold tick
  dsimp only
  split
  · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
  · split
    · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
    · split
      · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
      · apply travel_safe
        exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

def homeForRespawn (s : Session) : Session := Id.run do
  if s.health != 0 || !inNether s.game.world.generator then return s
  let l := other s
  let w := worldFor l
  if canStand w l.spawnPoint then return enter s l w l.spawnPoint l.portals
  let some f := nearest w l.portals l.spawnPoint | return travel s ⟨s.player,true⟩
  return enter s l w f.base l.portals

end Voxel.Portals
