import Voxel.World

namespace Voxel.FarmRules

abbrev Stage := Fin 8

def moistureStep (moisture : Stage) (selected wet crop : Bool) : Option Stage :=
  if !selected then some moisture else if wet then some 7 else if moisture.val > 0 then
    some ⟨moisture.val-1,by omega⟩ else if crop then some 0 else none

theorem irrigated_full (m : Stage) (crop : Bool) : moistureStep m true true crop = some 7 := rfl
theorem dry_planted : moistureStep 0 true false true = some 0 := rfl

def growthBound (center : Nat) (adjacent : Nat) (crowded : Bool) : Nat :=
  (if crowded then 800 else 400) / (4+4*center+adjacent)

def ageStep (age : Stage) (light roll : Nat) : Stage :=
  if light ≥ 9 && roll == 0 then ⟨min 7 (age.val+1),by omega⟩ else age

theorem ageStep_bounded (age : Stage) (light roll : Nat) :
    age.val ≤ (ageStep age light roll).val ∧ (ageStep age light roll).val ≤ age.val+1 := by
  unfold ageStep
  split <;> simp <;> omega

def seedsDropped (age : Stage) (a b c : Fin 15) : Nat :=
  (if a.val ≤ age.val then 1 else 0)+(if b.val ≤ age.val then 1 else 0)+(if c.val ≤ age.val then 1 else 0)

theorem seeds_bounded (age : Stage) (a b c : Fin 15) : seedsDropped age a b c ≤ 3 := by
  unfold seedsDropped
  split <;> split <;> split <;> decide

def selected (p : Pos) (tick : Nat) : Bool := Id.run do
  let mut state := (hash (p.x/16,p.y/128,p.z/16,tick)).toUInt32
  let target := ((p.x%16).toNat.toUInt32 <<< 2) ||| ((p.z%16).toNat.toUInt32 <<< 10) |||
    ((p.y%128).toNat.toUInt32 <<< 18)
  for _ in [:80] do
    state := state*3+1013904223
    if state &&& 0x1fc3c3c == target then return true
  return false

def roll (p : Pos) (tick domain : Nat) (bound : Nat) : Nat :=
  (hash (p.x,p.y,p.z,tick,domain)).toNat % bound

end Voxel.FarmRules
