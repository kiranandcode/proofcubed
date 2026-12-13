import Voxel.Reachability
import Voxel.Workbench
import Voxel.Survival

namespace Voxel.CircuitItems
open Redstone

def top (p : Pos) : Pos := {p with y := p.y+1}

private def applyCircuit (s : Session) (c : Circuit) : Session :=
  let rails := RailPower.circuitChanged s.rails s.circuit c
  {s.withRailPower rails with circuit := c}

def sweep (s : Session) : Session :=
  if h : s.circuit.supports s.game.world then
    let checked := some ⟨s.game.world,(s.circuit.supports_eq _).symm ▸ h⟩
    {s with circuit := {s.circuit with checked}}
  else
    let keep := s.circuit.parts.filter (fun (p,_) => supported s.game.world p)
    let drops := s.circuit.parts.foldl (fun items (p,part) =>
      if supported s.game.world p then items else Drops.spawn items (top p) part.item 1) s.drops
    {applyCircuit s ((compile keep).withFeeds s.circuit.detectorFeeds) with drops}

theorem sweep_safe (s : Session) (h : s.WellFormed) : (sweep s).WellFormed := by
  unfold sweep
  split <;> exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

def touches (support : Pos) (x y z radius height : Int) : Bool :=
  let bottom := 1000*(support.y+1)
  x+radius > 1000*support.x+125 && x-radius < 1000*support.x+875 &&
  z+radius > 1000*support.z+125 && z-radius < 1000*support.z+875 &&
  y+height > bottom && y < bottom+250

def occupied (s : Session) (p : Pos) (kind : PlateKind) : Bool :=
  let body := fun (b : Physics.Body) r h => touches p b.x b.y b.z r h
  (s.health > 0 && body (Survival.body s) Physics.radius Physics.height) ||
  s.cows.animal.any (fun c => c.health > 0 && body c.body Grazers.radius Grazers.cowHeight) ||
  s.pigs.pig.any (fun m => m.health > 0 && body m.body Pigs.radius Pigs.height) ||
  s.creatures.mob.any (fun m => m.health > 0 && body m.body Physics.radius Physics.height) ||
  (kind == .wood && (s.drops.any (fun d => d.count > 0 && touches p d.x d.y d.z 125 250) ||
   s.boats.any (fun b => touches p b.x b.y b.z Boats.radius Boats.height) ||
   s.carts.any (fun c => let (x,z) := c.xy s.rails; touches p x (c.height s.rails) z 490 700)))

def scan (s : Session) (now : PlateTime) : Circuit := Id.run do
  if !s.circuit.hasPlates then return s.circuit
  let mut parts := s.circuit.parts
  let mut changed := false
  let mut signalChanged := false
  for i in [:parts.size] do
    let (p,.plate kind deadline) := parts[i]! | continue
    if deadline.isSome && deadline != some now then continue
    let next := samplePlate now (occupied s p kind) deadline
    if deadline != next then
      parts := parts.set! i (p,.plate kind next)
      changed := true
      signalChanged := signalChanged || deadline.isSome != next.isSome
  if signalChanged then return (compile parts).withFeeds s.circuit.detectorFeeds
  if changed then return {s.circuit with parts, board := index parts, checked := none}
  return s.circuit

def plates (s : Session) (edge : Bool) : Session :=
  if edge && s.circuit.hasPlates then applyCircuit s (scan s (plateTime (s.worldTime*2/5))) else s

theorem plates_safe (s : Session) (edge : Bool) (h : s.WellFormed) : (plates s edge).WellFormed := by
  unfold plates
  split <;> exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

def install (s : Session) (support : Pos) : Session := Id.run do
  if s.health == 0 || !s.inReach support then return s
  let stack := Workbench.hotbarStack s
  let some part := itemPart stack.name | return s
  if s.hasSapling support || s.hasTorch (top support) || s.rails.has (top support) || s.crops.any (fun c => c.1 == support) then return s
  if stack.count == 0 || !supported s.game.world support || (s.circuit.at? support).isSome then return s
  let bag := Workbench.consumeSelected s
  return {applyCircuit bag (change s.circuit support (some part)) with message := "Component placed."}

def toggle (s : Session) (p : Pos) : Session :=
  if s.health == 0 || !s.inReach p || !supported s.game.world p then s else
    match s.circuit.at? p with
    | some (.lever on) => {applyCircuit s (change s.circuit p (some (.lever (!on)))) with
                                  message := if on then "Lever off." else "Lever on."}
    | _ => s

def lift (s : Session) (p : Pos) : Session :=
  if s.health == 0 || !s.inReach p then s else
    match s.circuit.at? p with
    | some part => {applyCircuit s (change s.circuit p none) with
                           drops := Drops.spawn s.drops (top p) part.item 1,
                           message := "Component lifted."}
    | none => s

end Voxel.CircuitItems
