import Voxel.Slots

namespace Voxel.Armour
open Crafting

def blank : Array Stack := Array.replicate 4 {}

def accepts (i : Nat) (s : Stack) : Bool :=
  s.count == 0 || (s.count == 1 && (identify s.name).any (fun (p,_) => p.index == i))

def valid (cells : Array Stack) := cells.size == 4 &&
  cells.toList.zipIdx.all fun (s,i) => Slots.valid s && accepts i s

def protection (cells : Array Stack) : Nat := Id.run do
  let mut points := 0
  let mut limit := 0
  let mut remaining := 0
  for s in cells do
    if s.count == 0 then continue
    let some (p,m) := identify s.name | continue
    let d := maxDamage p m
    points := points+p.points
    limit := limit+d
    remaining := remaining+(d-s.wear)
  return if limit == 0 then 0 else 1+(points-1)*remaining/limit

structure Hit where
  cells : Array Stack
  damage : Nat
  carry : Nat
  deriving Repr, BEq

def wearPiece (amount : Nat) (s : Stack) : Stack :=
  if s.count == 0 then s else
    let wear := s.wear+amount
    if wear ≥ durability s.name then {} else {s with wear}

theorem wearPiece_breaks (amount : Nat) (s : Stack) (used : s.count ≠ 0)
    (broken : durability s.name ≤ s.wear+amount) : wearPiece amount s = {} := by
  simp [wearPiece,used,broken]

theorem wearPiece_intact (amount : Nat) (s : Stack) (used : s.count ≠ 0)
    (survives : s.wear+amount < durability s.name) :
    wearPiece amount s = {s with wear := s.wear+amount} := by
  simp [wearPiece,used,Nat.not_le_of_lt survives]

def hit (cells : Array Stack) (carry amount : Nat) : Hit :=
  if amount == 0 then ⟨cells,0,carry⟩ else
    let scaled := amount*(25-protection cells)+carry
    let worn := cells.map (wearPiece amount)
    ⟨worn,scaled/25,scaled%25⟩

theorem no_hit (cells : Array Stack) (carry : Nat) : hit cells carry 0 = ⟨cells,0,carry⟩ := rfl

theorem hit_rounding (cells : Array Stack) (carry amount : Nat) (positive : 0 < amount) :
    (hit cells carry amount).damage*25+(hit cells carry amount).carry =
      amount*(25-protection cells)+carry := by
  simp only [hit,show (amount == 0) = false by simp [Nat.ne_of_gt positive],Bool.false_eq_true,ite_false]
  omega

theorem hit_damage_le (cells : Array Stack) (carry amount : Nat) (bounded : carry < 25) :
    (hit cells carry amount).damage ≤ amount := by
  by_cases zero : amount = 0
  · simp [zero,hit]
  simp only [hit,show (amount == 0) = false by simp [zero],Bool.false_eq_true,ite_false]
  have h := Nat.mul_le_mul_left amount (Nat.sub_le 25 (protection cells))
  omega

end Voxel.Armour
