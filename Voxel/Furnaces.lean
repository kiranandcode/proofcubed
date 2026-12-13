import Voxel.World
import Voxel.Slots

namespace Voxel.Furnaces
open Crafting Lean

def iron := "default:stone_with_iron"
def ingot := "default:steel_ingot"
def cookTime : Nat := 500

def recipe (ingredient : String) : String × Nat :=
  if ingredient == iron then (ingot,cookTime)
  else if ingredient == "default:cobble" then ("default:stone",cookTime)
  else if (woods.lookup ingredient).isSome then ("overworld:charcoal",cookTime)
  else if ingredient == "default:stone_with_diamond" then ("default:diamond",cookTime)
  else if ingredient == "default:stone_with_gold" then ("default:gold_ingot",cookTime)
  else if ingredient == Fishing.raw then (Fishing.cooked,cookTime)
  else if ingredient == "mobs:pork_raw" then ("mobs:pork_cooked",cookTime)
  else if ingredient == "farming:flour" then ("farming:bread",750)
  else if ingredient == "default:sand" then ("default:glass",cookTime)
  else if ingredient == "default:clay_lump" then ("default:clay_brick",cookTime)
  else ("",cookTime)

def duration (ingredient : String) := (recipe ingredient).2

private theorem duration_pos (n : String) : 0 < duration n := by
  unfold duration recipe
  repeat' first | split | decide

def fuelTime (name : String) : Nat :=
  if name == "bucket:bucket_lava" then 50000
  else if name == "default:coal_lump" || name == "overworld:charcoal" then 4000
  else if name == "default:stick" || name == "default:sapling" then 250
  else if name == "default:chest" || name == "overworld:workbench" || woods.any (fun (log, plank) => name == log || name == plank) then 750
  else 0

def heatCapacities : List Nat := [0,250,750,4000,50000]

structure State where
  input : Stack := {}
  fuel : Stack := {}
  output : Stack := {}
  burn : Nat := 0
  burnTotal : Nat := 0
  cook : Nat := 0
  deriving Inhabited, Repr, BEq, DecidableEq, FromJson, ToJson

def State.cells (f : State) : Array Stack := #[f.input,f.fuel,f.output]

def canCook (f : State) : Bool :=
  let product := (recipe f.input.name).1
  !product.isEmpty && f.input.wear == 0 && f.input.count > 0 &&
    (f.output.count == 0 || (f.output.name == product && f.output.wear == 0)) &&
    f.output.count < Slots.capacity (Stack.of product 1)

def State.withCells (f : State) (slots : Array Stack) : State :=
  let next := {f with input := slots[0]?.getD {}, fuel := slots[1]?.getD {}, output := slots[2]?.getD {}}
  if Slots.alike next.input f.input && canCook next then next else {next with cook := 0}

private def ignite (f : State) : State :=
  if f.burn == 0 && canCook f && f.fuel.count > 0 && fuelTime f.fuel.name > 0 then
    let heat := fuelTime f.fuel.name
    {f with fuel := f.fuel.takeOne, burn := heat, burnTotal := heat}
  else f

def tick (f : State) : State :=
  let hot := ignite f
  let cool := {hot with burn := hot.burn-1, burnTotal := if hot.burn ≤ 1 then 0 else hot.burnTotal}
  if hot.burn == 0 || !canCook hot then {cool with cook := 0}
  else if hot.cook+1 ≥ duration hot.input.name then
    {cool with input := hot.input.takeOne, output := Stack.of (recipe hot.input.name).1 (hot.output.count+1), cook := 0}
  else {cool with cook := hot.cook+1}

def valid (f : State) : Bool :=
  f.cells.all Slots.valid && f.cook < duration f.input.name && f.burn ≤ f.burnTotal &&
    heatCapacities.contains f.burnTotal && (f.burn != 0 || f.burnTotal == 0) &&
    (f.cook == 0 || canCook f)

theorem tick_material_count (f : State) : (tick f).input.count + (tick f).output.count = f.input.count + f.output.count := by
  have a : (ignite f).input = f.input := by unfold ignite; split <;> rfl
  have b : (ignite f).output = f.output := by unfold ignite; split <;> rfl
  unfold tick
  dsimp only
  split
  · simp [a,b]
  · rename_i running
    split
    · have ready : canCook (ignite f) = true := by simp at running; exact running.2
      have has : (ignite f).input.count > 0 := by simp [canCook] at ready; omega
      simp only [Stack.takeOne_count,Stack.of,a,b] at *
      omega
    · simp [a,b]

theorem cook_bounded (f : State) : (tick f).cook < duration f.input.name := by
  have same : (ignite f).input = f.input := by unfold ignite; split <;> rfl
  unfold tick
  dsimp only
  split
  · exact duration_pos _
  split
  · exact duration_pos _
  · rename_i h
    simp [same] at h
    exact h

theorem finish_recipe (f : State) (heat : 0 < f.burn) (ready : canCook f = true)
    (done : duration f.input.name ≤ f.cook+1) :
    (tick f).input = f.input.takeOne ∧ (tick f).output = Stack.of (recipe f.input.name).1 (f.output.count+1) ∧
      (tick f).fuel = f.fuel ∧ (tick f).cook = 0 := by
  have burning : (f.burn == 0) = false := by simp; omega
  simp [tick,ignite,burning,ready,done]

theorem finish_cook (f : State) (ore : f.input.name = iron) (heat : 0 < f.burn)
    (ready : canCook f = true) (done : cookTime ≤ f.cook+1) :
    (tick f).input = f.input.takeOne ∧ (tick f).output = Stack.of ingot (f.output.count+1) ∧
      (tick f).fuel = f.fuel ∧ (tick f).cook = 0 := by
  simpa [ore,recipe] using finish_recipe f heat ready (by simpa [ore,duration,recipe] using done)

theorem finish_fish (f : State) (fish : f.input.name = Fishing.raw) (heat : 0 < f.burn)
    (ready : canCook f = true) (done : cookTime ≤ f.cook+1) :
    (tick f).input = f.input.takeOne ∧ (tick f).output = Stack.of Fishing.cooked (f.output.count+1) ∧
      (tick f).fuel = f.fuel ∧ (tick f).cook = 0 := by
  have product : recipe Fishing.raw = (Fishing.cooked,cookTime) := rfl
  simpa [fish,product] using finish_recipe f heat ready (by simpa [duration,fish,product] using done)

theorem blocked_preserves_stacks (f : State) (blocked : canCook f = false) :
    (tick f).cells = f.cells ∧ (tick f).burn = f.burn-1 ∧ (tick f).cook = 0 := by
  simp [tick,ignite,blocked,State.cells]

abbrev Table := Array (Pos × State)

def get (table : Table) (p : Pos) : State :=
  ((table.find? (fun slot => slot.1 == p)).map Prod.snd).getD {}

def erase (table : Table) (p : Pos) : Table := table.filter (fun slot => slot.1 != p)

def put (table : Table) (p : Pos) (f : State) : Table :=
  if f = {} then erase table p else
    match table.findIdx? (fun slot => slot.1 == p) with
    | some i => table.set! i (p,f)
    | none => table.push (p,f)

def advance (table : Table) : Table := Id.run do
  let mut next := table
  for h : i in [:table.size] do
    let (p,f) := table[i]
    if f.burn > 0 || f.cook > 0 || (f.fuel.count > 0 && fuelTime f.fuel.name > 0 && canCook f) then
      next := next.set! i (p,tick f)
  return next

end Voxel.Furnaces
