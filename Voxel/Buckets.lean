import Voxel.FirstPerson
import Voxel.SlotProofs

namespace Voxel.Buckets
open Crafting

def empty := "bucket:bucket_empty"
def full := "bucket:bucket_water"
def lava := "bucket:bucket_lava"
def milk := "bucket:bucket_milk"

def selected (s : Session) : Bool := Slots.bucketName (Workbench.hotbarStack s).name

inductive Use where | scoop | pour | scoopLava | pourLava deriving BEq, Inhabited, Repr

def Use.input : Use → String | .scoop | .scoopLava => empty | .pour => full | .pourLava => lava
def Use.output : Use → String | .scoop => full | .scoopLava => lava | .pour | .pourLava => empty
def Use.block : Use → Block | .scoop | .scoopLava => .air | .pour => .water | .pourLava => .lava

def Use.accepts (kind : Use) (b : Block) : Bool := match kind with
  | .scoop => b == .water
  | .scoopLava => b.isLavaSource
  | .pour | .pourLava => b.passable

def useAt (s : Session) (p : Pos) (kind : Use) : Session := Id.run do
  let w := Workbench.layout s
  if s.health == 0 || !s.canReach p Sight.liquidReach || !kind.accepts (s.game.world.get p) then return s
  if h : w.hotbar < w.slots.size then
    if w.slots[w.hotbar] ≠ Stack.of kind.input 1 then return s
    let bag := Workbench.replaceSlots s (w.slots.set w.hotbar (Stack.of kind.output 1) h) w.held
    let world := s.game.world.set p kind.block
    let rails := if s.game.world.get p == kind.block then bag.rails else RailPower.blockChanged bag.rails s.circuit p
    return {bag.withRailPower rails with
      game := {bag.game with world}
      groundRevision := if kind == .pourLava || kind == .scoopLava || (s.game.world.get p).isLava then s.groundRevision+1 else s.groundRevision
      waterRevision := s.waterRevision+1
      lavaSchedule := s.wakeLava world [p]
      waterQueue := s.waterQueue.map (fun q => Flow.wakeEdit q world p (s.game.world.get p) kind.block)
      message := match kind with | .scoop | .scoopLava => "Filled bucket." | .pour => "Placed water." | .pourLava => "Placed lava."}
  return s

def swapSelected (s : Session) (input output : String) : Option Session :=
  let pack := Workbench.layout s
  if s.health > 0 && pack.slots[pack.hotbar]? == some (Stack.of input 1) then
    some (Workbench.replaceSlots s (pack.slots.set! pack.hotbar (Stack.of output 1)) pack.held)
  else none

def useAim (s : Session) (yaw pitch : Int) : Session :=
  let eye := (s.body.getD (Physics.spawn s.player)).eye
  let tool := (Workbench.hotbarStack s).name
  if tool == empty then
    match bucketSourceFrom s.game.world eye yaw pitch with
    | some p => useAt s p (if (s.game.world.get p).isLavaSource then .scoopLava else .scoop)
    | none => {s with message := "Aim at a liquid source."}
  else if tool == full || tool == lava then
    match crosshairFrom s.game.world eye yaw pitch Sight.liquidReach with
    | some (_,adjacent) =>
      if tool == full && s.game.world.generator.isNether && s.canReach adjacent Sight.liquidReach then
        let bag := (swapSelected s full empty).getD s
        {bag with message := "The water evaporated."}
      else useAt s adjacent (if tool == lava then .pourLava else .pour)
    | none => {s with message := "Aim at a block face."}
  else if tool == milk && (crosshairFrom s.game.world eye yaw pitch Sight.liquidReach).isSome then
    (swapSelected s milk empty).getD s
  else s

end Voxel.Buckets
