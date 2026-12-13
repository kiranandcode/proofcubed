import Voxel.FirstPerson
import Voxel.Reachability
import Voxel.Workbench

namespace Voxel.TorchItems
open Torches

def selected (s : Session) : Bool := (Workbench.hotbarStack s).name == item

def place (s : Session) (support cell : Pos) : Session := Id.run do
  if s.health == 0 || !selected s || !s.inReach support then return s
  let some t := placement s.game.world support cell | return {s with message := "The torch needs a solid support."}
  if s.hasSapling {cell with y := cell.y-1} || s.hasTorch cell || s.rails.has cell ||
      (s.circuit.at? {cell with y := cell.y-1}).isSome || s.crops.any (fun c => {c.1 with y := c.1.y+1} == cell) then
    return {s with message := "The torch needs clear space."}
  return {(Workbench.consumeSelected s).notifyRailNeighbors cell with torches := s.torches.push t, message := "Placed torch."}

def aimed (s : Session) (yaw pitch : Int) : Option (Nat × Rat) := Id.run do
  let eye := (s.body.getD (Physics.spawn s.player)).eye
  let mut best : Option (Nat × Rat) := none
  for h : i in [:s.torches.size] do
    let t := s.torches[i]
    let (cx,cy,cz) := t.point 4
    if (cx-eye.1).natAbs > 5500 || (cy-eye.2.1).natAbs > 5500 || (cz-eye.2.2).natAbs > 5500 then continue
    let (lo,hi) := t.pickBox
    if let some d := Sight.hitBox s.game.world eye yaw pitch Sight.blockReachMm lo hi then
      if best.all (fun pair => d < pair.2) then best := some (i,d)
  return best

def lift (s : Session) (idx : Nat) : Session := Id.run do
  let some t := s.torches[idx]? | return s
  if s.health == 0 || !s.inReach t.cell then return s
  return {s.notifyRailNeighbors t.cell with
    torches := s.torches.eraseIdxIfInBounds idx, drops := Drops.spawn s.drops t.cell item,
    message := "Recovered torch."}

def sweep (s : Session) : Session :=
  if s.torches.all (supported s.game.world) then s else
    let (stay,fallen) := s.torches.partition (supported s.game.world)
    let next := fallen.foldl (fun (v : Session) t => v.notifyRailNeighbors t.cell) s
    {s.withRailPower next.rails with torches := stay,drops := fallen.foldl (fun ds t => Drops.spawn ds t.cell item) s.drops}

theorem sweep_safe (s : Session) (h : s.WellFormed) : (sweep s).WellFormed := by
  unfold sweep
  split <;> exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

end Voxel.TorchItems
