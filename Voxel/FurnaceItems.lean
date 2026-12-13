import Voxel.ChestItems
import Voxel.Furnaces

namespace Voxel.FurnaceItems
open Crafting Furnaces

private def shiftPlayer (t : ChestItems.Transfer) (i : Nat) : ChestItems.Transfer :=
  let hot := (t.source.toList.take Slots.hotbarSize).toArray
  let main := (t.source.toList.drop Slots.hotbarSize).toArray
  if i < Slots.hotbarSize then
    let m := ChestItems.transfer ⟨hot,main,t.held⟩ i false true false
    ⟨m.source ++ m.destination,t.destination,m.held⟩
  else
    let m := ChestItems.transfer ⟨main,hot,t.held⟩ (i-Slots.hotbarSize) false true false
    ⟨m.destination ++ m.source,t.destination,m.held⟩

private def shiftMachine (t : ChestItems.Transfer) (i : Nat) : ChestItems.Transfer :=
  if h : i < t.destination.size then
    let (pack,rest) := Slots.insertPack t.source t.destination[i] (i == 2)
    {t with source := pack, destination := t.destination.set i rest h}
  else t

private def outputAmount (v held : Stack) (right : Bool) : Nat :=
  if held.count == 0 then (if right then (v.count+1)/2 else v.count)
  else if Slots.alike v held && v.count+held.count ≤ Slots.capacity v then v.count else 0

private def collect (t : ChestItems.Transfer) (right : Bool) : ChestItems.Transfer :=
  if h : 2 < t.destination.size then
    let v := t.destination[2]
    let toMove := outputAmount v t.held right
    let (rest,held) := Slots.transfer v t.held toMove
    {t with destination := t.destination.set 2 rest h, held}
  else t

def move (pack machine : Array Stack) (held : Stack) (fromFurnace : Bool) (i : Nat)
    (right shift : Bool) : ChestItems.Transfer :=
  let t := ChestItems.Transfer.mk pack machine held
  if shift then
    if fromFurnace then shiftMachine t i else shiftPlayer t i
  else if fromFurnace && i == 2 then collect t right
  else ChestItems.interact pack machine held fromFurnace i right false

private theorem stock_append (a b : Array Stack) (name : String) (wear : Nat) :
    Slots.stock (a ++ b) name wear = Slots.stock a name wear + Slots.stock b name wear := by
  simp [Slots.stock]

private theorem shiftPlayer_conserves (t : ChestItems.Transfer) (i : Nat) (name : String) (wear : Nat) :
    ChestItems.quantity (shiftPlayer t i) name wear = ChestItems.quantity t name wear := by
  let hot := (t.source.toList.take Slots.hotbarSize).toArray
  let main := (t.source.toList.drop Slots.hotbarSize).toArray
  have part : Slots.stock hot name wear + Slots.stock main name wear = Slots.stock t.source name wear := by
    rw [← stock_append]
    have equal : hot ++ main = t.source := by
      apply Array.toList_inj.mp
      simp [hot,main]
    rw [equal]
  unfold shiftPlayer
  split
  · have moved := ChestItems.transfer_conserves ⟨hot,main,t.held⟩ i false true false name wear
    simp only [ChestItems.quantity] at moved ⊢
    rw [stock_append]
    dsimp only [hot,main] at moved part
    omega
  · have moved := ChestItems.transfer_conserves ⟨main,hot,t.held⟩ (i-Slots.hotbarSize) false true false name wear
    simp only [ChestItems.quantity] at moved ⊢
    rw [stock_append]
    dsimp only [hot,main] at moved part
    omega

private theorem shiftMachine_conserves (t : ChestItems.Transfer) (i : Nat) (name : String) (wear : Nat) :
    ChestItems.quantity (shiftMachine t i) name wear = ChestItems.quantity t name wear := by
  unfold shiftMachine
  split
  · rename_i h
    let pair := Slots.insertPack t.source t.destination[i] (i == 2)
    have inserted := Slots.insertPack_conserves t.source t.destination[i] (i == 2) name wear
    have removed := Slots.stock_set t.destination i h pair.2 name wear
    dsimp only [ChestItems.quantity]
    dsimp only [pair] at removed
    omega
  · rfl

private theorem collect_conserves (t : ChestItems.Transfer) (right : Bool) (name : String) (wear : Nat) :
    ChestItems.quantity (collect t right) name wear = ChestItems.quantity t name wear := by
  unfold collect
  split
  · rename_i h
    let v := t.destination[2]
    let n := outputAmount v t.held right
    let pair := Slots.transfer v t.held n
    have dst := Slots.stock_set t.destination 2 h pair.1 name wear
    have moved := Slots.transfer_conserves v t.held n name wear
    change Slots.quantity pair.1 name wear + Slots.quantity pair.2 name wear = _ at moved
    dsimp only [ChestItems.quantity]
    change _ + Slots.stock (t.destination.set 2 pair.1 h) name wear + Slots.quantity pair.2 name wear = _
    dsimp only [v] at moved
    omega
  · rfl

theorem move_conserves (pack machine : Array Stack) (held : Stack) (fromFurnace : Bool) (i : Nat)
    (right shift : Bool) (name : String) (wear : Nat) :
    ChestItems.quantity (move pack machine held fromFurnace i right shift) name wear =
      ChestItems.quantity ⟨pack,machine,held⟩ name wear := by
  unfold move
  split
  · split
    · exact shiftMachine_conserves ..
    · exact shiftPlayer_conserves ..
  · split
    · exact collect_conserves ..
    · exact ChestItems.interact_conserves ..

def act (s : Session) (p : Pos) (fromFurnace : Bool) (i : Nat) (right shift : Bool) : Session :=
  if s.openFurnace == some p && s.canUseFurnace p then
    let w := Workbench.layout s
    let f := get s.furnaces p
    let moved := move w.slots f.cells w.held fromFurnace i right shift
    let bag := Workbench.replaceSlots s moved.source moved.held
    let output := f.output
    let earned := if fromFurnace && i == 2 && (moved.destination[2]?.getD (default : Stack)).count < output.count then
      Milestones.record s.earned (.smelt output.name) else s.earned
    {bag with furnaces := put s.furnaces p (f.withCells moved.destination), earned}
  else s

theorem collect_fish_badge (s : Session) (p : Pos) (right shift : Bool)
    (opened : s.openFurnace = some p) (usable : s.canUseFurnace p = true)
    (fish : (get s.furnaces p).output.name = Fishing.cooked) :
    (act s p true 2 right shift).earned =
      if ((move (Workbench.layout s).slots (get s.furnaces p).cells
          (Workbench.layout s).held true 2 right shift).destination[2]?.getD (default : Stack)).count < (get s.furnaces p).output.count
      then Milestones.record s.earned (.smelt Fishing.cooked) else s.earned := by
  simp [act,opened,usable,fish]

end Voxel.FurnaceItems
