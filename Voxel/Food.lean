import Voxel.Workbench

namespace Voxel.Food

def meal : String → Option (Nat × String)
  | "overworld:fish_raw" => some (2,"Ate a raw fish.")
  | "overworld:fish_cooked" => some (5,"Ate a cooked fish.")
  | "mobs:pork_raw" => some (3,"Ate a raw porkchop.")
  | "mobs:pork_cooked" => some (8,"Ate a cooked porkchop.")
  | "overworld:golden_apple" => some (42,"Ate a golden apple.")
  | "default:apple" => some (4,"Ate an apple.")
  | "farming:bread" => some (5,"Ate bread.")
  | _ => none

def useHand (s : Session) : Option Session :=
  let held := Workbench.hotbarStack s
  if s.health == 0 || held.count == 0 then none
  else match meal held.name with
    | none => none
    | some (points,notice) =>
      some {(Workbench.consumeSelected s) with health := min 20 (s.health+points), message := notice}

theorem useHand_health {s next : Session} (used : useHand s = some next) (valid : s.health ≤ 20) :
    s.health ≤ next.health ∧ next.health ≤ 20 := by
  unfold useHand at used
  dsimp only at used
  split at used
  · cases used
  · split at used
    · cases used
    · cases used
      dsimp only
      omega

end Voxel.Food
