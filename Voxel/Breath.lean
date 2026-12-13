namespace Voxel.Breath

def capacity : Nat := 750
def interval : Nat := 50

structure Result where
  air : Nat
  elapsed : Nat
  damage : Nat
  deriving Repr, BEq

def step (under : Bool) (air elapsed : Nat) : Result :=
  if !under then ⟨capacity,0,0⟩
  else if air > 0 then ⟨min capacity air - 1,0,0⟩
  else if elapsed+1 ≥ interval then ⟨0,0,2⟩
  else ⟨0,elapsed+1,0⟩

theorem surfaced (air elapsed : Nat) : step false air elapsed = ⟨capacity,0,0⟩ := rfl

theorem damage_iff (under : Bool) (air elapsed : Nat) :
    (step under air elapsed).damage = 2 ↔ under = true ∧ air = 0 ∧ interval ≤ elapsed+1 := by
  cases under <;> simp [step]
  split <;> (try split) <;> simp_all <;> omega

theorem bounds (under : Bool) (air elapsed : Nat) :
    (step under air elapsed).air ≤ capacity ∧ (step under air elapsed).elapsed < interval := by
  unfold step
  split <;> (try split) <;> (try split) <;>
    simp_all [capacity,interval] <;> omega

end Voxel.Breath
