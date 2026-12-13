import Lean.Data.Json.FromToJson.Basic
import Std
import Voxel.Armour
import Voxel.FishItems

namespace Voxel.Crafting
open Lean

structure Stack where
  name : String := ""
  count : Nat := 0
  wear : Nat := 0
  deriving Inhabited, Repr, BEq, DecidableEq, ToJson

def Stack.of (name : String) (count : Nat) : Stack := ⟨name,count,0⟩

private def optional [FromJson α] (j : Json) (key : String) (fallback : α) : Except String α :=
  match j.getObjVal? key with
  | .ok v => fromJson? v
  | .error _ => pure fallback

instance : FromJson Stack where
  fromJson? j := return ⟨← j.getObjValAs? String "name", ← j.getObjValAs? Nat "count", ← optional j "wear" 0⟩

def emptyGrid : Array Stack := Array.replicate 9 {}

structure WorkbenchState where
  cells : Array Stack := emptyGrid
  extra : List Stack := []
  cursor : Nat := 0
  ingredient : Nat := 0
  slots : Array Stack := #[]
  held : Stack := {}
  hotbar : Nat := 0
  overflow : Array Stack := #[]
  deriving Inhabited, Repr, BEq, ToJson

instance : FromJson WorkbenchState where
  fromJson? j := return {
    cells := ← j.getObjValAs? (Array Stack) "cells", extra := ← j.getObjValAs? (List Stack) "extra",
    cursor := ← j.getObjValAs? Nat "cursor", ingredient := ← j.getObjValAs? Nat "ingredient",
    slots := ← optional j "slots" #[], hotbar := ← optional j "hotbar" 0,
    held := ← optional j "held" {}, overflow := ← optional j "overflow" #[] }

inductive Pattern
  | shaped (rows : List (List String))
  | shapeless (ingredients : List String)
  deriving Repr, BEq

structure Recipe where
  output : Stack
  pattern : Pattern
  replacements : List (String × Stack) := []
  deriving Repr, BEq

structure Registry where

  items : List (String × List String) := []
  aliases : List (String × String) := []

  recipes : List Recipe := []
  deriving Repr

def Registry.resolve (r : Registry) (name : String) : String :=
  (r.aliases.lookup name).getD name

def Registry.normalize (r : Registry) (s : Stack) : Stack :=
  let name := r.resolve s.name
  if name.isEmpty || s.name.isEmpty || s.count == 0 then {} else {s with name}

private def accepts (r : Registry) (item required : String) : Bool :=
  if required.startsWith "group:" then
    let groups := (required.drop 6).toString.splitOn ","
    match r.items.lookup item with
    | some actual => groups.all actual.contains
    | none => false
  else item == r.resolve required

private structure Cell where
  x : Nat
  y : Nat
  name : String

private def occupied (rows : List (List String)) : List Cell :=
  rows.zipIdx.flatMap fun (row,y) => row.zipIdx.filterMap fun (name,x) =>
    if name.isEmpty then none else some ⟨x,y,name⟩

private def origin (cs : List Cell) : Nat × Nat :=
  match cs with
  | [] => (0,0)
  | c :: rest => rest.foldl (fun (x,y) p => (min x p.x, min y p.y)) (c.x,c.y)

private def shapedMatches (r : Registry) (cells required : List Cell) : Bool :=
  let (cx,cy) := origin cells
  let (rx,ry) := origin required
  cells.length == required.length && !cells.isEmpty &&
    (cells.zip required).all fun (cell,need) =>
      cell.x-cx == need.x-rx && cell.y-cy == need.y-ry && accepts r cell.name need.name

private def assign (r : Registry) : List String → List String → Bool
  | [], cells => cells.isEmpty
  | need :: rest, cells =>
    cells.zipIdx.any fun (item,i) =>
      accepts r item need && assign r rest (cells.eraseIdx i)

private def Recipe.matches (rec : Recipe) (r : Registry) (cells : List Cell) : Bool :=
  match rec.pattern with
  | .shaped rows => shapedMatches r cells (occupied rows)
  | .shapeless needs =>
    needs.length == cells.length && !cells.isEmpty && assign r needs (cells.map (·.name))

private def Recipe.priority (rec : Recipe) : Nat :=
  let grouped (xs : List String) := xs.any (·.startsWith "group:")
  match rec.pattern with
  | .shaped rows => if grouped rows.flatten then 3 else 4
  | .shapeless xs => if grouped xs then 1 else 2

def Registry.findRecipe (r : Registry) (input : Array Stack) : Option Recipe := Id.run do
  if input.size != 9 then return none
  let slots := input.toList.zipIdx.filterMap fun (s,i) =>
    let s := r.normalize s
    if s.count == 0 then none else some (Cell.mk (i % 3) (i / 3) s.name)
  if slots.isEmpty then return none
  let mut best : Option Recipe := none
  for recipe in r.recipes do
    if let some previous := best then
      if recipe.priority < previous.priority then continue
    let output := r.normalize recipe.output
    if output.count > 0 && (r.items.lookup output.name).isSome then
      if recipe.matches r slots then best := some recipe
  return best

def Stack.takeOne (s : Stack) : Stack :=
  if s.count ≤ 1 then {} else {s with count := s.count - 1}

theorem Stack.takeOne_count (s : Stack) : s.takeOne.count = s.count - 1 := by
  unfold takeOne
  split <;> simp_all <;> omega

structure Result where
  output : Stack
  cells : Array Stack

  replacements : List Stack := []
  deriving Repr, BEq, ToJson

private def consume (r : Registry) (recipe : Recipe) (input : Array Stack) : Result := Id.run do
  let cells := input.map r.normalize
  let output := r.normalize recipe.output
  if recipe.replacements.isEmpty then return ⟨output, cells.map Stack.takeOne, []⟩
  let mut pairs := recipe.replacements
  let mut remaining := #[]
  let mut extras := #[]
  for s in cells do
    if s.count > 0 then
      if let some i := pairs.findIdx? (fun (need,_) => accepts r s.name need) then
        let replacement := r.normalize (pairs[i]!).2
        pairs := pairs.eraseIdx i
        if s.count == 1 then
          remaining := remaining.push replacement
        else
          remaining := remaining.push s.takeOne
          extras := extras.push replacement
        continue
    remaining := remaining.push s.takeOne
  return ⟨output, remaining, extras.toList⟩

def craft (r : Registry) (cells : Array Stack) : Option Result :=
  (r.findRecipe cells).map fun recipe => consume r recipe cells

theorem craft_consumes (r : Registry) (cells : Array Stack) (recipe : Recipe)
    (chosen : r.findRecipe cells = some recipe) (plain : recipe.replacements = []) :
    (craft r cells).map Result.cells = some ((cells.map r.normalize).map Stack.takeOne) := by
  simp [craft, chosen, consume, plain, Id.run] <;> rfl

def woods : List (String × String) := [
  ("default:tree","default:wood"), ("default:jungletree","default:junglewood"),
  ("default:pine_tree","default:pine_wood"), ("default:acacia_tree","default:acacia_wood"),
  ("default:aspen_tree","default:aspen_wood")]

def betaPlanks : List (String × String) :=
  woods.map fun (log,plank) => if log == "default:pine_tree" || log == "default:aspen_tree" then (log,"default:wood") else (log,plank)

private def bushes := [
  ("default:bush_stem","default:wood"), ("default:acacia_bush_stem","default:acacia_wood"),
  ("default:pine_bush_stem","default:pine_wood")]

private def plankRecipes (materials : List (String × String)) (count : Nat) : List Recipe :=
  materials.map fun (log,plank) => ⟨⟨plank,count,0⟩,.shaped [[log]],[]⟩

private def pickRecipe (material output : String) : Recipe :=
  ⟨⟨output,1,0⟩,.shaped [[material,material,material],["","group:stick",""],["","group:stick",""]],[]⟩

private def fishingRods : List Recipe :=
  let stick := "default:stick"
  let line := "overworld:string"
  let shape := [["","",stick],["",stick,line],[stick,"",line]]
  [shape,shape.map List.reverse].map fun grid => ⟨Stack.of Fishing.rod 1,.shaped grid,[]⟩

private def toolRecipes (material suffix : String) : List Recipe :=
  let stick := "group:stick"
  let shaped := fun name shape => Recipe.mk (Stack.of name 1) (.shaped shape) []
  let axe := [[material, material], [material, stick], ["", stick]]
  let hoe := [[material, material], ["", stick], ["", stick]]
  [shaped ("default:shovel_"++suffix) [[material],[stick],[stick]],
   shaped ("default:sword_"++suffix) [[material],[material],[stick]],
   shaped ("default:axe_"++suffix) axe, shaped ("default:axe_"++suffix) (axe.map List.reverse),
   shaped ("farming:hoe_"++suffix) hoe, shaped ("farming:hoe_"++suffix) (hoe.map List.reverse)]

def storageMaterials : List (String × String) :=
  [("default:steel_ingot","default:steelblock"), ("default:gold_ingot","default:goldblock"),
   ("default:diamond","default:diamondblock")]

private def storageRecipes : List Recipe := storageMaterials.flatMap fun (unit,block) =>
  [⟨Stack.of block 1,.shaped (List.replicate 3 (List.replicate 3 unit)),[]⟩,
   ⟨Stack.of unit 9,.shaped [[block]],[]⟩]

private def balancedStorage (r : Recipe) (material : String × String) : Bool :=
  let weight := fun (name : String) =>
    if name == material.1 then 1 else if name == material.2 then 9 else 0
  let input := match r.pattern with
    | .shaped rows => rows.flatten
    | .shapeless names => names
  let cost := (input.map weight).sum
  cost == weight r.output.name * r.output.count && r.replacements.isEmpty

theorem storage_balance (r : Recipe) (registered : r ∈ storageRecipes)
    (material : String × String) (listed : material ∈ storageMaterials) :
    balancedStorage r material = true := by
  have checked : storageRecipes.all (fun rec => storageMaterials.all (balancedStorage rec)) = true := by decide
  exact List.all_eq_true.mp (List.all_eq_true.mp checked r registered) material listed

def survivalGame : Registry := {
  items := storageMaterials.map (fun (_,b) => (b,["cracky"])) ++ Armour.materials.flatMap (fun m => Armour.pieces.map (fun p => (Armour.name p m,["armour"]))) ++
    [("overworld:glowstone_dust",[]),("overworld:glowstone",[]),("overworld:soul_sand",[]),
     (Fishing.rod,[]),(Fishing.raw,["food"]),(Fishing.cooked,["food"]),("overworld:bow",[]),("overworld:arrow",[]),("overworld:string",[]),("overworld:feather",[]),("default:flint",[]),("overworld:flint_and_steel",[]),("mobs:leather",[]),("overworld:shears",[]),("default:sapling",["sapling","flammable"]),
     ("default:pine_sapling",["sapling","flammable"]),("default:aspen_sapling",["sapling","flammable"])] ++ woods.flatMap (fun (log,plank) => [(log,["tree","choppy","oddly_breakable_by_hand","flammable"]),
    (plank,["wood","choppy","oddly_breakable_by_hand","flammable"])]) ++
    bushes.map (fun (b,_) => (b,["choppy","oddly_breakable_by_hand","flammable"])) ++
    ["wood","stone","steel","gold","diamond"].flatMap (fun m => [("default:sword_"++m,["sword"]),
      ("default:shovel_"++m,["shovel"]),("default:axe_"++m,["axe"]),("farming:hoe_"++m,["hoe"])]) ++
    [("overworld:workbench",["choppy","flammable"]),("mobs:pork_raw",["food"]),("mobs:pork_cooked",["food"]),("default:gold_ingot",[]),("carts:powerrail",[]),("carts:detector_rail",[]),("default:torch",[]),("redstone:dust",[]),("redstone:wood_pressure_plate",["flammable"]),("redstone:stone_pressure_plate",[]),("redstone:lever",[]),("redstone:lamp",[]),("boats:boat",["flammable"]),("carts:rail",[]),("carts:furnace_cart",[]),("carts:chest_cart",[]),("carts:cart",[]),("farming:flour",[]),("farming:bread",["food"]),("farming:wheat",[]),("farming:seed_wheat",[]),
     ("default:diamond",[]),("default:pick_diamond",["pickaxe"]),("default:pick_gold",["pickaxe"]),("default:pick_steel",["pickaxe"]),("default:stick",["stick","flammable"]), ("default:pick_wood",[]), ("default:pick_stone",[]),
     ("redstone:dispenser",["cracky"]), ("default:furnace",["cracky"]), ("default:steel_ingot",[]), ("bucket:bucket_empty",[]),
     ("default:stone",["cracky","stone"]), ("default:cobble",["cracky","stone"]), ("default:chest",["choppy","oddly_breakable_by_hand","flammable"]),
     ("default:sand",["crumbly","falling_node","sand"]), ("default:sandstone",["crumbly","cracky"]), ("default:glass",["cracky","oddly_breakable_by_hand"]),
     ("default:brick",["cracky"]), ("default:clay",["crumbly"]), ("default:clay_lump",[]), ("default:clay_brick",[]),
     ("wool:white",["wool","flammable"]), ("overworld:golden_apple",["food"]), ("overworld:bowl",[]), ("overworld:compass",[]), ("overworld:clock",[])]
  aliases := [("tree","default:tree"), ("wood","default:wood"), ("mapgen_tree","default:tree"), ("Stick","default:stick")]
  recipes := fishingRods ++ storageRecipes ++ Armour.materials.flatMap (fun m => Armour.pieces.map (fun p =>
    ⟨Stack.of (Armour.name p m) 1,.shaped (Armour.shape p m),[]⟩)) ++ plankRecipes betaPlanks 4 ++ plankRecipes bushes 1 ++ [
    ⟨Stack.of "default:sandstone" 1,.shaped (List.replicate 2 (List.replicate 2 "group:sand")),[]⟩,
    ⟨Stack.of "default:clay" 1,.shaped (List.replicate 2 (List.replicate 2 "default:clay_lump")),[]⟩,
    ⟨Stack.of "default:brick" 1,.shaped (List.replicate 2 (List.replicate 2 "default:clay_brick")),[]⟩,
    ⟨Stack.of "wool:white" 1,.shaped (List.replicate 2 (List.replicate 2 "overworld:string")),[]⟩,
    ⟨Stack.of "overworld:golden_apple" 1,.shaped [["default:goldblock","default:goldblock","default:goldblock"],
      ["default:goldblock","default:apple","default:goldblock"],["default:goldblock","default:goldblock","default:goldblock"]],[]⟩,
    ⟨Stack.of "overworld:bowl" 4,.shaped [["group:wood","","group:wood"],["","group:wood",""]],[]⟩,
    ⟨Stack.of "overworld:compass" 1,.shaped [["","default:steel_ingot",""],
      ["default:steel_ingot","redstone:dust","default:steel_ingot"],["","default:steel_ingot",""]],[]⟩,
    ⟨Stack.of "overworld:clock" 1,.shaped [["","default:gold_ingot",""],
      ["default:gold_ingot","redstone:dust","default:gold_ingot"],["","default:gold_ingot",""]],[]⟩,
    ⟨Stack.of "redstone:dispenser" 1,.shaped [
      ["default:cobble","default:cobble","default:cobble"],
      ["default:cobble","overworld:bow","default:cobble"],
      ["default:cobble","redstone:dust","default:cobble"]],[]⟩,
    ⟨Stack.of "overworld:glowstone" 1,.shaped (List.replicate 2 (List.replicate 2 "overworld:glowstone_dust")),[]⟩,
    ⟨Stack.of "overworld:bow" 1,.shaped [["","default:stick","overworld:string"],["default:stick","","overworld:string"],["","default:stick","overworld:string"]],[]⟩,
    ⟨Stack.of "overworld:bow" 1,.shaped [["overworld:string","default:stick",""],["overworld:string","","default:stick"],["overworld:string","default:stick",""]],[]⟩,
    ⟨Stack.of "overworld:arrow" 4,.shaped [["default:flint"],["default:stick"],["overworld:feather"]],[]⟩,
    ⟨Stack.of "overworld:flint_and_steel" 1,.shaped [["default:steel_ingot",""],["","default:flint"]],[]⟩,
    ⟨Stack.of "overworld:flint_and_steel" 1,.shaped [["","default:steel_ingot"],["default:flint",""]],[]⟩,
    ⟨Stack.of "overworld:shears" 1,.shaped [["","default:steel_ingot"],["default:steel_ingot",""]],[]⟩,
    ⟨Stack.of "overworld:shears" 1,.shaped [["default:steel_ingot",""],["","default:steel_ingot"]],[]⟩,
    ⟨Stack.of "overworld:workbench" 1,.shaped [["group:wood","group:wood"],["group:wood","group:wood"]],[]⟩,
    ⟨⟨"default:torch",4,0⟩,.shaped [["default:coal_lump"],["group:stick"]],[]⟩,
    ⟨⟨"default:torch",4,0⟩,.shaped [["overworld:charcoal"],["group:stick"]],[]⟩,
    ⟨⟨"redstone:wood_pressure_plate",1,0⟩,.shaped [["group:wood","group:wood"]],[]⟩,
    ⟨⟨"redstone:stone_pressure_plate",1,0⟩,.shaped [["default:stone","default:stone"]],[]⟩,
    ⟨⟨"redstone:lever",1,0⟩,.shaped [["group:stick"],["group:stone"]],[]⟩,
    ⟨⟨"redstone:lamp",1,0⟩,.shaped [["redstone:dust","default:coal_lump","redstone:dust"],
      ["","group:wood",""]],[]⟩,
    ⟨⟨"default:stick",4,0⟩,.shaped [["group:wood"],["group:wood"]],[]⟩,
    ⟨⟨"farming:flour",1,0⟩,.shapeless ["farming:wheat","farming:wheat","farming:wheat","farming:wheat"],[]⟩,
    ⟨⟨"carts:rail",18,0⟩,.shaped [["default:steel_ingot","group:wood","default:steel_ingot"],
      ["default:steel_ingot","","default:steel_ingot"],["default:steel_ingot","group:wood","default:steel_ingot"]],[]⟩,
    ⟨⟨"default:chest",1,0⟩,.shaped [["group:wood","group:wood","group:wood"],
      ["group:wood","","group:wood"],["group:wood","group:wood","group:wood"]],[]⟩,
    ⟨⟨"default:furnace",1,0⟩,.shaped [["group:stone","group:stone","group:stone"],
      ["group:stone","","group:stone"],["group:stone","group:stone","group:stone"]],[]⟩,
    ⟨⟨"carts:powerrail",6,0⟩,.shaped [["default:gold_ingot","","default:gold_ingot"],
      ["default:gold_ingot","group:stick","default:gold_ingot"],["default:gold_ingot","redstone:dust","default:gold_ingot"]],[]⟩,
    ⟨⟨"carts:detector_rail",6,0⟩,.shaped [["default:steel_ingot","","default:steel_ingot"],
      ["default:steel_ingot","redstone:stone_pressure_plate","default:steel_ingot"],["default:steel_ingot","redstone:dust","default:steel_ingot"]],[]⟩,
    ⟨⟨"carts:rail",16,0⟩,.shaped [["default:steel_ingot","","default:steel_ingot"],
      ["default:steel_ingot","group:stick","default:steel_ingot"],["default:steel_ingot","","default:steel_ingot"]],[]⟩,
    ⟨⟨"carts:furnace_cart",1,0⟩,.shaped [["default:furnace"],["carts:cart"]],[]⟩,
    ⟨⟨"carts:chest_cart",1,0⟩,.shaped [["default:chest"],["carts:cart"]],[]⟩,
    ⟨⟨"carts:cart",1,0⟩,.shaped [["default:steel_ingot","","default:steel_ingot"],
      ["default:steel_ingot","default:steel_ingot","default:steel_ingot"]],[]⟩,
    ⟨⟨"boats:boat",1,0⟩,.shaped [["group:wood","","group:wood"],["group:wood","group:wood","group:wood"]],[]⟩,
    ⟨⟨"bucket:bucket_empty",1,0⟩,.shaped [["default:steel_ingot","","default:steel_ingot"],["","default:steel_ingot",""]],[]⟩,
    ⟨⟨"farming:bread",1,0⟩,.shaped [["farming:wheat","farming:wheat","farming:wheat"]],[]⟩,
    pickRecipe "group:wood" "default:pick_wood", pickRecipe "group:stone" "default:pick_stone",
    pickRecipe "default:steel_ingot" "default:pick_steel",pickRecipe "default:gold_ingot" "default:pick_gold",
    pickRecipe "default:diamond" "default:pick_diamond"] ++
    toolRecipes "group:wood" "wood" ++ toolRecipes "group:stone" "stone" ++
    toolRecipes "default:steel_ingot" "steel" ++ toolRecipes "default:gold_ingot" "gold" ++
    toolRecipes "default:diamond" "diamond"
}

def minetestGame : Registry := {survivalGame with recipes :=
  ⟨Stack.of "default:stick" 4,.shaped [["group:wood"]],[]⟩ :: survivalGame.recipes ++ [
    ⟨Stack.of "default:sand" 4,.shaped [["default:sandstone"]],[]⟩,
    ⟨Stack.of "default:clay_lump" 4,.shaped [["default:clay"]],[]⟩,
    ⟨Stack.of "default:clay_brick" 4,.shaped [["default:brick"]],[]⟩]}

theorem survival_stick_recipes :
    (survivalGame.recipes.filter (fun r => r.output.name == "default:stick")) =
      [⟨Stack.of "default:stick" 4,.shaped [["group:wood"],["group:wood"]],[]⟩] := by rfl

end Voxel.Crafting
