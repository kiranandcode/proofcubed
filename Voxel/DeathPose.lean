import Voxel.Physics

namespace Voxel.DeathPose
open Lean

inductive Kind where | walker | pig | cow | skeleton | spider | sheep
  deriving Repr, BEq, Inhabited, ToJson, FromJson

structure Pose where
  kind : Kind
  x : Int
  y : Int
  z : Int
  yaw : Int
  age : Nat := 0
  deriving Repr, BEq, Inhabited, ToJson, FromJson

def start (kind : Kind) (b : Physics.Body) (yaw : Int) : Pose :=
  ⟨kind,b.x,b.y,b.z,yaw,0⟩

def bodyTicks := 50
def lifetime := bodyTicks+13

def step (p : Pose) : Option Pose :=
  if p.age+1 < lifetime then some {p with age := p.age+1} else none

theorem step_expires (p : Pose) (h : lifetime ≤ p.age+1) : step p = none := by
  simp [step, Nat.not_lt.mpr h]

theorem step_advances (p q : Pose) (h : step p = some q) :
    q.age = p.age+1 ∧ q.age < lifetime := by
  unfold step at h
  split at h
  · cases h
    exact ⟨rfl, by assumption⟩
  · contradiction

def angle (age : Float) : Float := (min 1 (max 0 (age*1.6/50)).sqrt)*1.5707963267948966

end Voxel.DeathPose
