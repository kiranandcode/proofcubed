import Lean.Data.Json.FromToJson.Basic
import Voxel.Tools

namespace Voxel.VehicleDamage

abbrev Counter := Fin 41

instance : Lean.ToJson Counter := ⟨fun d => Lean.toJson d.val⟩
instance : Lean.FromJson Counter where
  fromJson? j := do
    let n ← j.getNat?
    if h : n < 41 then return ⟨n,h⟩ else throw "Invalid vehicle damage"

def strike (d : Counter) (name : String) : Option Counter :=
  let force := if (Tools.identify name).isSome then Tools.melee name else 1
  let total := d.val + 10*force
  if h : total < 41 then some ⟨total,h⟩ else none

def recover (d : Counter) (clock : Nat) : Counter :=
  if clock%5 == 2 || clock%5 == 4 then ⟨d.val-1,by omega⟩ else d

theorem recover_le (d : Counter) (clock : Nat) : (recover d clock).val ≤ d.val := by
  unfold recover
  split <;> simp

end Voxel.VehicleDamage
