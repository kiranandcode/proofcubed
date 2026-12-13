import Voxel.ModelCheck
import Voxel.Simulation
import Lean.Data.Json.FromToJson.Basic

namespace Voxel.SurvivalSearch
open Lean

inductive Input where
  | wait | forward | jump | forwardJump
  deriving ToJson, BEq

def advance (s : Session) (action : Input) : Session :=
  let forward : Int := if action == .forward || action == .forwardJump then 1 else 0
  Simulation.tick s {yaw := s.yaw, forward, jump := action == .jump || action == .forwardJump}

def choices : List Input := [.wait, .forward, .jump, .forwardJump]

inductive Goal where
  | airborne | hurt | dead | grounded | collected | surfaced | submerged
  deriving BEq

def reached (start : Session) (goal : Goal) (s : Session) : Bool :=
  match goal with
  | .airborne => s.health > 0 && !Physics.bodyInWater s.game.world (Survival.body s) &&
      !Physics.supported s.game.world (Survival.body s)
  | .grounded => s.health > 0 && Physics.supported s.game.world (Survival.body s)
  | .hurt => s.health < start.health
  | .dead => s.health == 0
  | .collected => s.pickups > start.pickups
  | .surfaced => s.health > 0 && !Physics.eyeInWater s.game.world (Survival.body s)
  | .submerged => s.health > 0 && Physics.eyeInWater s.game.world (Survival.body s)

def find (s : Session) (goal : Goal) (depth : Nat) : Option (List Input) :=
  ModelCheck.search advance choices (reached s goal) depth s

theorem find_sound {s : Session} {g : Goal} {n : Nat} {trace : List Input}
    (h : find s g n = some trace) :
    trace.length ≤ n ∧ (∀ a ∈ trace, a ∈ choices) ∧ reached s g (trace.foldl advance s) = true :=
  ModelCheck.search_sound _ h

theorem find_complete {s : Session} {g : Goal} {n : Nat} {trace : List Input}
    (len : trace.length ≤ n) (legal : ∀ a ∈ trace, a ∈ choices)
    (win : reached s g (trace.foldl advance s) = true) : (find s g n).isSome = true :=
  ModelCheck.search_complete _ len legal win

end Voxel.SurvivalSearch
