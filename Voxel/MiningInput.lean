import Voxel.Digging
import Voxel.Transport
import Voxel.CircuitItems
import Voxel.Saplings

namespace Voxel.MiningInput

inductive Hit where
  | miss
  | actor
  | terrain (pos : Pos) (b : Block)
  | torch (pos : Pos) (index : Nat)
  | rail (pos : Pos)
  | circuit (support : Pos) (part : Redstone.Part)
  | wildGrass (support : Pos)
  | sapling (support : Pos)
  | crop (support : Pos)
  deriving Inhabited

def pick (s : Session) (yaw pitch : Int) : Hit := Id.run do
  if let some actor := Transport.target s yaw pitch true then
    match actor with
    | .rail p => return .rail p
    | .torch i => if let some t := s.torches[i]? then return .torch t.cell i
    | _ => return .actor
  if let some p := Saplings.aimed s yaw pitch then return .sapling p
  if let some (p,wild) := TallGrass.aimed s yaw pitch then return if wild then .wildGrass p else .crop p
  let some (p,adjacent) := crosshairFrom s.game.world (Survival.body s).eye yaw pitch | return .miss
  if CircuitItems.top p == adjacent then
    if let some part := s.circuit.at? p then return .circuit p part
  return .terrain p (s.game.world.get p)

private def fixtureStrength (s : Session) (hardness : Float32) : Float32 :=
  let held := (Workbench.hotbarStack s).name
  let speed : Float32 := if (Tools.identify held).any (fun k => k.1 == .sword) then 1.5 else 1
  let player := Survival.body s
  let wet := if Physics.eyeInWater s.game.world player then speed/5 else speed
  let adjusted := if player.grounded then wet else wet/5
  adjusted/hardness/30

def view (s : Session) : Hit → Digging.View
  | .miss => .miss
  | .actor => .entity
  | .terrain p b => .block ⟨p,b⟩ ((Survival.digStrength s b).getD 0)
  | .torch p _ => .block ⟨p,.air⟩ 1
  | .sapling support | .crop support | .wildGrass support => .block ⟨Crops.above support,.air⟩ 1
  | .rail p => .block ⟨p,.air⟩ (fixtureStrength s 0.7)
  | .circuit support part =>
    .block ⟨CircuitItems.top support,.air⟩ (match part with
      | .lever _ | .plate .. => fixtureStrength s 0.5
      | .wire | .lamp => 1)

private def wear (s : Session) : Session :=
  Workbench.wearPick s (Tools.digWear (Workbench.hotbarStack s).name)

def complete (s : Session) (h : Hit) : Session := Id.run do
  if s.health == 0 then return s
  match h with
  | .terrain p _ => return Survival.dig s p
  | .torch _ i =>
    let next := TorchItems.lift s i
    return if next.torches.size < s.torches.size then wear next else next
  | .rail p =>
    let next := Railway.recoverRail s p
    return if next.rails.has p then next else if s.rails.has p then wear next else next
  | .circuit p _ =>
    let next := CircuitItems.lift s p
    return if (s.circuit.at? p).isSome && (next.circuit.at? p).isNone then wear next else next
  | .sapling p => return Saplings.uproot s p
  | .wildGrass p => return TallGrass.recover s p
  | .crop p =>
    unless s.inReach p do return s
    let next := Crops.takeCrop s p
    return if next.crops.size < s.crops.size then wear next else next
  | _ => return s

structure Clock extends Digging.Progress where
  remainderMs : Nat := 0
  pendingPress : Bool := false
  wasHeld : Bool := false
  deriving Inhabited

def frame (s : Session) (clock : Clock) (yaw pitch : Int) (pressed held : Bool) (dt : Nat) :
    Session × Clock × Bool := Id.run do
  let elapsed := clock.remainderMs + dt
  let mut edge := pressed || clock.pendingPress || (held && !clock.wasHeld)
  let mut progress := clock.toProgress
  let mut state := s
  let mut acted := false
  for _ in [:elapsed/50] do
    let hit := if edge || held then pick state yaw pitch else Hit.miss
    let (next,removed) := Digging.step progress (view state hit) edge held
    if removed.isSome then
      state := complete state hit
      acted := true
    progress := next
    edge := false
  return (state,{toProgress := progress, remainderMs := elapsed%50, pendingPress := edge, wasHeld := held},acted)

end Voxel.MiningInput
