import Voxel.Chests
import Voxel.WorkbenchProofs

namespace Voxel.ChestItems
open Crafting

structure Transfer where
  source : Array Stack
  destination : Array Stack
  held : Stack
  deriving BEq, Repr

def transfer (t : Transfer) (i : Nat) (right shift toPack : Bool) : Transfer :=
  if h : i < t.source.size then
    let src := t.source[i]
    if shift then
      let (dst,rest) := if toPack then Slots.insertPack t.destination src true else Slots.insert t.destination src
      {t with source := t.source.set i rest h, destination := dst}
    else
      let (held,cell) := Slots.click t.held src right
      {t with source := t.source.set i cell h, held}
  else t

def quantity (t : Transfer) (name : String) (wear : Nat) : Nat :=
  Slots.stock t.source name wear + Slots.stock t.destination name wear + Slots.quantity t.held name wear

theorem transfer_conserves (t : Transfer) (i : Nat) (right shift toPack : Bool) (name : String) (wear : Nat) :
    quantity (transfer t i right shift toPack) name wear = quantity t name wear := by
  unfold transfer
  split
  · rename_i bound
    split
    · cases toPack with
      | false =>
        have src := Slots.stock_set t.source i bound (Slots.insert t.destination t.source[i]).2 name wear
        have added := Slots.insert_conserves t.destination t.source[i] name wear
        simp [quantity]
        omega
      | true =>
        have src := Slots.stock_set t.source i bound (Slots.insertPack t.destination t.source[i] true).2 name wear
        have added := Slots.insertPack_conserves t.destination t.source[i] true name wear
        simp [quantity]
        omega
    · have src := Slots.stock_set t.source i bound (Slots.click t.held t.source[i] right).2 name wear
      have clicked := Slots.click_conserves t.held t.source[i] right name wear
      dsimp only [quantity]
      omega
  · rfl

private def reverse (t : Transfer) : Transfer := ⟨t.destination,t.source,t.held⟩

def interact (pack chest : Array Stack) (held : Stack) (fromChest : Bool) (i : Nat)
    (right shift : Bool) : Transfer :=
  let t := Transfer.mk pack chest held
  if fromChest then reverse (transfer (reverse t) i right shift true) else transfer t i right shift false

theorem interact_conserves (pack chest : Array Stack) (held : Stack) (fromChest : Bool) (i : Nat)
    (right shift : Bool) (name : String) (wear : Nat) :
    quantity (interact pack chest held fromChest i right shift) name wear =
      quantity ⟨pack,chest,held⟩ name wear := by
  unfold interact
  split
  · simpa only [quantity,reverse,Nat.add_comm (Slots.stock _ name wear) (Slots.stock _ name wear)] using
      transfer_conserves (reverse ⟨pack,chest,held⟩) i right shift true name wear
  · apply transfer_conserves

def act (s : Session) (p : Pos) (fromChest : Bool) (i : Nat) (right shift : Bool) : Session :=
  if s.openChest == some p && s.storageInRange p && !(shift && s.game.world.get p == .dispenser) then
    let w := Workbench.layout s
    let window := s.chestView p
    let moved := interact w.slots (window.read s.chests) w.held fromChest i right shift
    let bag := Workbench.replaceSlots s moved.source moved.held
    {bag with chests := window.write s.chests moved.destination}
  else s

def cartAct (s : Session) (index : Nat) (fromChest : Bool) (i : Nat) (right shift : Bool) : Session := Id.run do
  if s.openCart != some index || !s.cartInRange index then return s
  let some cart := s.carts[index]? | return s
  let some cargo := cart.cargo | return s
  let w := Workbench.layout s
  let moved := interact w.slots cargo w.held fromChest i right shift
  let bag := Workbench.replaceSlots s moved.source moved.held
  return {bag with carts := s.carts.setIfInBounds index {cart with cargo := some moved.destination}}

theorem cartAct_conserves (s : Session) (index i : Nat) (side right shift : Bool) (name : String)
    (wear : Nat) (cart : Rails.Cart) (cells : Array Stack) (h : s.carts[index]? = some cart)
    (cargo : cart.cargo = some cells) (ready : s.crafting.slots.size = Slots.size) :
    let n := cartAct s index side i right shift
    quantity ⟨n.crafting.slots,((n.carts[index]?).bind (·.cargo)).getD #[],n.crafting.held⟩ name wear =
      quantity ⟨s.crafting.slots,cells,s.crafting.held⟩ name wear := by
  have hi : index < s.carts.size := (Array.getElem?_eq_some_iff.mp h).1
  have layout : Workbench.layout s = s.crafting := by simp [Workbench.layout,ready]
  simp only [cartAct, h, cargo, layout, Id.run, pure]
  split
  · simp [h,cargo]
  · simp [Workbench.replaceSlots, hi]
    exact interact_conserves ..

theorem dispenser_shift (s : Session) (p : Pos) (container : Bool) (i : Nat) (right : Bool)
    (block : s.game.world.get p = .dispenser) : act s p container i right true = s := by
  simp [act,block]

theorem act_frame (s : Session) (p q : Pos) (fromChest : Bool) (i : Nat) (right shift : Bool) (other : (s.chestView p).contains q = false) :
    Chests.get (act s p fromChest i right shift).chests q = Chests.get s.chests q := by
  unfold act
  split
  · exact Chests.View.write_other _ _ _ _ other
  · rfl

theorem act_conserves (s : Session) (p : Pos) (fromChest : Bool) (i : Nat) (right shift : Bool)
    (name : String) (wear : Nat) (ready : s.crafting.slots.size = Slots.size) :
    let next := act s p fromChest i right shift
    quantity ⟨next.crafting.slots,(s.chestView p).read next.chests,next.crafting.held⟩ name wear =
      quantity ⟨s.crafting.slots,(s.chestView p).read s.chests,s.crafting.held⟩ name wear := by
  have layout : Workbench.layout s = s.crafting := by simp [Workbench.layout,ready]
  unfold act
  split
  · dsimp only
    rw [layout, Chests.View.read_write]
    exact interact_conserves ..
  · rfl

end Voxel.ChestItems
