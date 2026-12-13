import Voxel.Crafting
import Voxel.Tools

namespace Voxel.Slots
open Crafting

def size := 36
def hotbarSize := 9
def blank : Array Stack := Array.replicate size {}

def durability (name : String) := if name.startsWith "armour:" then Armour.durability name else Tools.durability name

def bucketName (name : String) : Bool := name == "bucket:bucket_empty" || name == "bucket:bucket_water" || name == "bucket:bucket_milk" || name == "bucket:bucket_lava"

def capacity (s : Stack) : Nat := if s.name == "overworld:golden_apple" || s.name == "overworld:saddle" || s.name.startsWith "overworld:record_" || s.name == "overworld:bow" || durability s.name > 0 || bucketName s.name || s.name == Fishing.raw || s.name == Fishing.cooked || s.name == "mobs:pork_raw" || s.name == "mobs:pork_cooked" || s.name == "boats:boat" || s.name == "carts:furnace_cart" || s.name == "carts:chest_cart" || s.name == "carts:cart" then 1 else if s.name == "default:snowball" then 16 else 64
def alike (a b : Stack) : Bool := a.name == b.name && a.wear == b.wear

def withCount (s : Stack) (n : Nat) : Stack := if n == 0 then {} else {s with count := n}

def valid (s : Stack) : Bool :=
  if s.count == 0 then s.name.isEmpty && s.wear == 0 else
    !s.name.isEmpty && s.count ≤ capacity s && (s.wear == 0 || s.wear < durability s.name)

def transfer (src dst : Stack) (n : Nat) : Stack × Stack :=
  if dst.count != 0 && !alike src dst then (src,dst) else
    let moved := min n (min src.count (capacity src - dst.count))
    if moved == 0 then (src,dst)
    else (withCount src (src.count-moved), withCount src (dst.count+moved))

def click (held cell : Stack) (right : Bool) : Stack × Stack :=
  if held.count == 0 then
    (transfer cell held (if right then (cell.count+1)/2 else cell.count)).swap

  else if cell.count != 0 && !(alike held cell || (held.name == cell.name && durability held.name > 0)) then (cell,held)
  else transfer held cell (if right then 1 else held.count)

def insertPass (emptyPass : Bool) : Nat → Nat → Array Stack → Stack → Array Stack × Stack
  | 0, _, cells, rest => (cells,rest)
  | fuel+1, i, cells, rest =>
    if rest.count == 0 then (cells,rest) else
      if h : i < cells.size then
        let cell := cells[i]
        if (cell.count == 0) == emptyPass then
          let (left,added) := transfer rest cell rest.count
          if left.count != rest.count then insertPass emptyPass fuel (i+1) (cells.set i added h) left
          else insertPass emptyPass fuel (i+1) cells rest
        else insertPass emptyPass fuel (i+1) cells rest
      else (cells,rest)

def insert (cells : Array Stack) (incoming : Stack) : Array Stack × Stack :=
  let (merged,rest) := insertPass false cells.size 0 cells incoming
  insertPass true merged.size 0 merged rest

def insertOrderedPass (emptyPass : Bool) (slots : Array Stack) (remaining : Stack) :
    List Nat → Array Stack × Stack
  | [] => (slots,remaining)
  | i :: rest =>
    if remaining.count == 0 then (slots,remaining)
    else if h : i < slots.size then
      if (slots[i].count == 0) == emptyPass then
        let (left,cell) := transfer remaining slots[i] remaining.count
        insertOrderedPass emptyPass (slots.set i cell h) left rest
      else insertOrderedPass emptyPass slots remaining rest
    else insertOrderedPass emptyPass slots remaining rest

def insertPack (slots : Array Stack) (incoming : Stack) (reverse : Bool) : Array Stack × Stack :=
  let forward := List.range' hotbarSize (size-hotbarSize) ++ List.range hotbarSize
  let order := if reverse then forward.reverse else forward
  let (merged,left) := insertOrderedPass false slots incoming order
  insertOrderedPass true merged left order

def quantity (s : Stack) (item : String) (wear : Nat) : Nat :=
  if s.name = item ∧ s.wear = wear then s.count else 0

theorem quantity_withCount (s : Stack) (n : Nat) (item : String) (wear : Nat) :
    quantity (withCount s n) item wear = if s.name = item ∧ s.wear = wear then n else 0 := by
  by_cases zero : n = 0 <;> simp [withCount, quantity, zero]

theorem transfer_conserves (src dst : Stack) (n : Nat) (item : String) (wear : Nat) :
    let pair := transfer src dst n
    quantity pair.1 item wear + quantity pair.2 item wear = quantity src item wear + quantity dst item wear := by
  unfold transfer
  split <;> rename_i compatible
  · rfl
  dsimp only
  split
  · rfl
  change quantity (withCount src _) item wear + quantity (withCount src _) item wear = _
  rw [quantity_withCount, quantity_withCount]
  unfold quantity
  simp [alike] at compatible
  by_cases zero : dst.count = 0
  · simp only [zero, ite_self, Nat.add_zero, Nat.zero_add]
    split <;> omega
  · obtain ⟨names,wears⟩ := compatible zero
    simp only [← names, ← wears]
    split <;> omega

theorem click_conserves (held cell : Stack) (right : Bool) (item : String) (wear : Nat) :
    let pair := click held cell right
    quantity pair.1 item wear + quantity pair.2 item wear = quantity held item wear + quantity cell item wear := by
  unfold click
  split
  · simpa [Nat.add_comm] using transfer_conserves cell held (if right then (cell.count+1)/2 else cell.count) item wear
  split
  · exact Nat.add_comm ..
  · apply transfer_conserves

end Voxel.Slots
