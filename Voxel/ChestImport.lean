import Voxel.ArmourGear
import Voxel.Chests
import Voxel.Furnaces
import Voxel.Nbt

namespace Voxel.Minecraft.ChestImport
open Crafting

abbrev Tally := Std.HashMap String Nat

private def note (t : Tally) (s : String) (n : Nat := 1) : Tally :=
  t.insert s (t[s]?.getD 0 + n)

private def intField (t : Nbt.Tag) (name : String) : Except String Int :=
  ((t.field name).bind Nbt.Tag.int?).elim (.error s!"Invalid chest integer {name}") .ok

private def treeNames : Array String := #["oak","spruce","birch","jungle","acacia","dark_oak"]

private def numeric (id damage : Int) : Option String := do
  if id == 334 then return "leather"
  if id == 335 && damage == 0 then return "milk_bucket"
  for (start,mat) in [(298,"leather"),(306,"iron"),(310,"diamond"),(314,"golden")] do
    if start ≤ id && id < start+4 then return mat ++ "_" ++ Armour.pieces[(id-start).toNat]!.key
  match id with
  | 17 | 162 | 5 =>
    if damage < 0 || (id == 17 && damage > 3) || (id == 162 && damage > 1) then none else
      let species ← treeNames[(if id == 162 then 4 else 0) + damage.toNat]?
      return species ++ (if id == 5 then "_planks" else "_log")
  | 351 => if damage == 3 then some "cocoa_beans" else if damage == 4 then some "lapis_lazuli" else none
  | 346 => return "fishing_rod"
  | 261 => return "bow"
  | 259 => return "flint_and_steel"
  | 359 => return "shears"
  | 263 => if damage == 0 then some "coal" else if damage == 1 then some "charcoal" else none
  | 269 => return "wooden_shovel" | 273 => return "stone_shovel" | 256 => return "iron_shovel" | 277 => return "diamond_shovel" | 284 => return "golden_shovel"
  | 270 => return "wooden_pickaxe" | 274 => return "stone_pickaxe" | 257 => return "iron_pickaxe" | 278 => return "diamond_pickaxe" | 285 => return "golden_pickaxe"
  | 271 => return "wooden_axe" | 275 => return "stone_axe" | 258 => return "iron_axe" | 279 => return "diamond_axe" | 286 => return "golden_axe"
  | 268 => return "wooden_sword" | 272 => return "stone_sword" | 267 => return "iron_sword" | 276 => return "diamond_sword" | 283 => return "golden_sword"
  | 290 => return "wooden_hoe" | 291 => return "stone_hoe" | 292 => return "iron_hoe" | 293 => return "diamond_hoe" | 294 => return "golden_hoe"
  | _ =>
    if damage != 0 then none else
      match id with
      | 6 => return "oak_sapling"
      | 79 => return "ice"
      | 50 => return "torch"
      | 1 => return "stone" | 2 => return "grass_block" | 3 => return "dirt"
      | 4 => return "cobblestone" | 18 => return "oak_leaves" | 23 => return "dispenser" | 54 => return "chest"
      | 15 => return "iron_ore" | 16 => return "coal_ore" | 58 => return "crafting_table" | 61 => return "furnace"
      | 262 => return "arrow" | 287 => return "string" | 288 => return "feather"
      | 327 => return "lava_bucket" | 13 => return "gravel" | 49 => return "obsidian" | 87 => return "netherrack"
      | 48 => return "mossy_cobblestone"
      | 329 => return "saddle" | 289 => return "gunpowder" | 322 => return "golden_apple"
      | 2256 => return "music_disc_13" | 2257 => return "music_disc_cat"
      | 88 => return "soul_sand" | 89 => return "glowstone" | 348 => return "glowstone_dust"
      | 12 => return "sand" | 24 => return "sandstone" | 20 => return "glass"
      | 281 => return "bowl" | 345 => return "compass" | 347 => return "clock"
      | 35 => return "white_wool"
      | 45 => return "bricks" | 21 => return "lapis_ore" | 82 => return "clay" | 337 => return "clay_ball" | 336 => return "brick"
      | 349 => return "cod" | 350 => return "cooked_cod"
      | 318 => return "flint"
      | 69 => return "lever" | 70 => return "stone_pressure_plate" | 72 => return "oak_pressure_plate"
      | 331 => return "redstone"
      | 42 => return "iron_block" | 41 => return "gold_block" | 57 => return "diamond_block"
      | 56 => return "diamond_ore" | 264 => return "diamond"
      | 14 => return "gold_ore" | 27 => return "powered_rail" | 28 => return "detector_rail" | 266 => return "gold_ingot"
      | 265 => return "iron_ingot" | 325 => return "bucket" | 326 => return "water_bucket"
      | 66 => return "rail" | 343 => return "furnace_minecart" | 342 => return "chest_minecart" | 328 => return "minecart" | 333 => return "oak_boat"
      | 319 => return "porkchop" | 320 => return "cooked_porkchop"
      | 295 => return "wheat_seeds" | 296 => return "wheat" | 297 => return "bread"
      | 444 => return "spruce_boat" | 445 => return "birch_boat" | 446 => return "jungle_boat"
      | 447 => return "acacia_boat" | 448 => return "dark_oak_boat"
      | 260 => return "apple" | 280 => return "stick" | _ => none

private def localName (id : String) : Option String :=
  match id with
  | "stone" => some "default:stone" | "grass_block" => some "default:dirt_with_grass"
  | "dirt" => some "default:dirt" | "cobblestone" => some "default:cobble"
  | "shears" => some "overworld:shears" | "oak_sapling" => some "default:sapling"
  | "oak_leaves" => some "default:leaves" | "dispenser" => some "redstone:dispenser" | "chest" => some "default:chest"
  | "oak_log" => some "default:tree" | "oak_planks" => some "default:wood"
  | "spruce_log" => some "default:pine_tree" | "spruce_planks" => some "default:pine_wood"
  | "birch_log" => some "default:aspen_tree" | "birch_planks" => some "default:aspen_wood"
  | "jungle_log" => some "default:jungletree" | "jungle_planks" => some "default:junglewood"
  | "acacia_log" => some "default:acacia_tree" | "acacia_planks" => some "default:acacia_wood"
  | "fishing_rod" => some Fishing.rod
  | "cod" => some Fishing.raw | "cooked_cod" => some Fishing.cooked
  | "bow" => some "overworld:bow" | "arrow" => some "overworld:arrow"
  | "string" => some "overworld:string" | "feather" => some "overworld:feather"
  | "lava_bucket" => some "bucket:bucket_lava" | "flint" => some "default:flint" | "flint_and_steel" => some "overworld:flint_and_steel"
  | "lever" => some "redstone:lever" | "stone_pressure_plate" => some "redstone:stone_pressure_plate"
  | "oak_pressure_plate" => some "redstone:wood_pressure_plate" | "redstone" => some "redstone:dust"
  | "mossy_cobblestone" => some "default:mossycobble"
  | "saddle" => some "overworld:saddle" | "gunpowder" => some "overworld:gunpowder"
  | "golden_apple" => some "overworld:golden_apple" | "cocoa_beans" => some "overworld:cocoa_beans"
  | "music_disc_13" | "record_13" => some "overworld:record_13"
  | "music_disc_cat" | "record_cat" => some "overworld:record_cat"
  | "glowstone" => some "overworld:glowstone" | "soul_sand" => some "overworld:soul_sand"
  | "glowstone_dust" => some "overworld:glowstone_dust"
  | "ice" => some "default:ice"
  | "gravel" => some "default:gravel" | "obsidian" => some "default:obsidian" | "netherrack" => some "overworld:netherrack"
  | "iron_block" => some "default:steelblock" | "gold_block" => some "default:goldblock" | "diamond_block" => some "default:diamondblock"
  | "diamond_ore" => some "default:stone_with_diamond" | "diamond" => some "default:diamond"
  | "gold_ore" | "raw_gold" => some "default:stone_with_gold" | "gold_ingot" => some "default:gold_ingot"
  | "powered_rail" => some "carts:powerrail" | "detector_rail" => some "carts:detector_rail"
  | "iron_ore" | "raw_iron" => some "default:stone_with_iron" | "coal_ore" => some "default:stone_with_coal"
  | "crafting_table" => some "overworld:workbench" | "furnace" => some "default:furnace" | "coal" => some "default:coal_lump"
  | "charcoal" => some "overworld:charcoal"
  | "iron_ingot" => some "default:steel_ingot" | "bucket" => some "bucket:bucket_empty"
  | "rail" => some "carts:rail" | "minecart" => some "carts:cart" | "chest_minecart" => some "carts:chest_cart" | "furnace_minecart" => some "carts:furnace_cart"
  | "boat" | "oak_boat" | "spruce_boat" | "birch_boat" | "jungle_boat" | "acacia_boat"
  | "dark_oak_boat" | "mangrove_boat" | "cherry_boat" | "pale_oak_boat" => some "boats:boat"
  | "wheat_seeds" => some "farming:seed_wheat" | "wheat" => some "farming:wheat"
  | "bread" => some "farming:bread"
  | "torch" => some "default:torch"
  | "sand" => some "default:sand" | "sandstone" => some "default:sandstone" | "glass" => some "default:glass"
  | "bricks" => some "default:brick" | "lapis_ore" => some "overworld:lapis_ore" | "clay" => some "default:clay" | "white_wool" => some "wool:white"
  | "bowl" => some "overworld:bowl"
  | "compass" => some "overworld:compass" | "clock" => some "overworld:clock"
  | "lapis_lazuli" => some "overworld:lapis_lazuli"
  | "clay_ball" => some "default:clay_lump" | "brick" => some "default:clay_brick"
  | "water_bucket" => some "bucket:bucket_water"
  | "porkchop" => some "mobs:pork_raw" | "cooked_porkchop" => some "mobs:pork_cooked"
  | "apple" => some "default:apple" | "stick" => some "default:stick"
  | "wooden_shovel" => some "default:shovel_wood" | "stone_shovel" => some "default:shovel_stone" | "iron_shovel" => some "default:shovel_steel" | "diamond_shovel" => some "default:shovel_diamond" | "golden_shovel" => some "default:shovel_gold"
  | "wooden_pickaxe" => some "default:pick_wood" | "stone_pickaxe" => some "default:pick_stone" | "iron_pickaxe" => some "default:pick_steel" | "diamond_pickaxe" => some "default:pick_diamond" | "golden_pickaxe" => some "default:pick_gold"
  | "wooden_axe" => some "default:axe_wood" | "stone_axe" => some "default:axe_stone" | "iron_axe" => some "default:axe_steel" | "diamond_axe" => some "default:axe_diamond" | "golden_axe" => some "default:axe_gold"
  | "wooden_sword" => some "default:sword_wood" | "stone_sword" => some "default:sword_stone" | "iron_sword" => some "default:sword_steel" | "diamond_sword" => some "default:sword_diamond" | "golden_sword" => some "default:sword_gold"
  | "wooden_hoe" => some "farming:hoe_wood" | "stone_hoe" => some "farming:hoe_stone" | "iron_hoe" => some "farming:hoe_steel" | "diamond_hoe" => some "farming:hoe_diamond" | "golden_hoe" => some "farming:hoe_gold"
  | "milk_bucket" => some "bucket:bucket_milk"
  | "leather" => some "mobs:leather"
  | key => do
    let [m,p] := key.splitOn "_" | none
    let mat ← Armour.materials.find? (fun v => v.key == (if m == "golden" then "gold" else m))
    return Armour.name (← Armour.pieces.find? (fun v => v.key == p)) mat

def legacyItemName (id variant : Nat) : Option String := (numeric id variant).bind localName

private def legacyId (name : String) : Option Int :=
  match name with
  | "log" => some 17 | "log2" => some 162 | "planks" => some 5
  | "fish" => some 349 | "cooked_fish" => some 350
  | "sapling" => some 6 | "leaves" => some 18 | "grass" => some 2 | _ => none

private def extraData (v : Option Nbt.Tag) (allowed : String) : Bool :=
  match v with
  | none => false
  | some (.compound fields) => fields.any (fun kv => kv.1 != allowed)
  | _ => true

private def stack (kind : String) (entry : Nbt.Tag) (version : Int) (t : Tally) : Except String (Option Stack × Tally) := do
  let countTag := entry.field "count" <|> entry.field "Count"
  let count ← match countTag with
    | none => if version ≥ 3837 then pure 1 else throw "Missing chest stack count"
    | some n => n.int?.elim (throw "Invalid chest stack count") pure
  if count ≤ 0 || count > 2147483647 then throw "Invalid chest stack count"
  let count := count.toNat
  let tag := entry.field "tag"
  let components := entry.field "components"
  let damageTag := (components.bind (·.field "minecraft:damage")) <|>
    (tag.bind (·.field "Damage")) <|> entry.field "Damage"
  let damage ← match damageTag with
    | none => pure 0
    | some n => n.int?.elim (throw "Invalid chest stack damage") pure
  if damage < 0 then throw "Negative chest stack damage"
  let some id := entry.field "id" | throw "Missing chest stack id"
  let (label, key) ← match id with
    | .number n => pure (s!"legacy:{n}:{damage}",numeric n damage)
    | .string raw =>
      let name := (raw.dropPrefix "minecraft:").toString
      let key := if version < 1451 then (legacyId name).map (numeric · damage) else none
      pure (raw,key.getD (some name))
    | _ => throw "Invalid chest stack id"
  let skipped := fun why => (none, note t (kind ++ " item " ++ label ++ ": " ++ why) count)
  let some key := key | return skipped "unsupported"
  let some name := localName key | return skipped "unsupported"
  if extraData tag "Damage" || extraData components "minecraft:damage" then return skipped "unsupported item data"
  let javaDur := Slots.durability name - 1
  if javaDur == 0 && damage != 0 && (id.int?.isNone && (legacyId ((label.dropPrefix "minecraft:").toString)).isNone) then
    return skipped "unsupported variant"
  if javaDur > 0 && damage.toNat > javaDur then return skipped "invalid tool damage"
  let wear := if javaDur == 0 then 0 else damage.toNat
  let v : Stack := {name,count,wear}
  if !Slots.valid v then return skipped "stack exceeds slot capacity"
  let t := if name == "boats:boat" && key != "boat" && key != "oak_boat" then
    note t (label ++ ": using wooden boat appearance") count else t
  return (some v,if key == "raw_iron" then note t (kind ++ " item raw iron represented as smeltable iron ore") count else t)

def playerArmour (player : Nbt.Tag) (version : Int) (tally : Tally) : Except String (Array Stack × Tally) := do
  let mut cells := Armour.blank
  let mut notes := tally
  let mut used : Std.HashSet Nat := ∅
  let mut equipped : Array (Nat × Nbt.Tag) := #[]
  if let some equipment := player.field "equipment" then
    for (key,i) in [("head",0),("chest",1),("legs",2),("feet",3)] do
      if let some item := equipment.field key then
        if (item.field "id").isSome then equipped := equipped.push (i,item)
  if let some inventory := player.field "Inventory" then
    let some entries := inventory.array? | throw "Invalid player inventory"
    for item in entries do
      let slot ← intField item "Slot"
      if 100 ≤ slot && slot ≤ 103 then equipped := equipped.push ((103-slot).toNat,item)
  for (i,item) in equipped do
    if used.contains i then throw "Duplicate player armour slot"
    used := used.insert i
    let (value,next) ← stack "player armour" item version notes
    notes := next
    if let some v := value then
      if Armour.accepts i v then cells := cells.set! i v
      else notes := note notes ("player armour in unsupported slot: " ++ v.name)
  return (cells,notes)

def readSlots (kind : String) (limit : Nat) (entity : Nbt.Tag) (version : Int) (tally : Tally) :
    Except String (Array Stack × Tally) := do
  let mut slots := Array.replicate limit {}
  let mut reports := tally
  let some contents := entity.field "Items" | return (slots,reports)
  let some stacks := contents.array? | throw s!"Invalid Minecraft {kind} item list"
  if stacks.size > limit then throw s!"Too many Minecraft {kind} stacks"
  let mut used : Std.HashSet Nat := ∅
  for v in stacks do
    let slot ← intField v "Slot"
    if slot < 0 || slot.toNat ≥ limit then throw s!"Invalid Minecraft {kind} slot"
    if used.contains slot.toNat then throw s!"Duplicate Minecraft {kind} slot"
    used := used.insert slot.toNat
    let (item, notes) ← stack kind v version reports
    reports := notes
    if let some item := item then slots := slots.set! slot.toNat item
  return (slots,reports)

def read (world : World) (root : Nbt.Tag) (cx cz : Int) (initial : Chests.Table) (tally : Tally) :
    Except String (Chests.Table × Tally) := do
  let data := (root.field "Level").getD root
  let some entities := data.field "block_entities" <|> data.field "TileEntities" | return (initial,tally)
  let some raw := entities.array? | throw "Invalid block entity list"
  let version := ((root.field "DataVersion").bind Nbt.Tag.int?).getD 0
  let mut table := initial
  let mut reports := tally
  let mut seen : Std.HashSet (Int × Int × Int) := ∅
  for entity in raw do
    let id := ((entity.field "id").bind Nbt.Tag.str?).getD ""
    let dispenser := ["Trap","minecraft:dispenser","dispenser"].contains id
    if !dispenser && !(["Chest","minecraft:chest","minecraft:trapped_chest","TrappedChest","chest"].contains id) then continue
    let p : Pos := ⟨← intField entity "x", ← intField entity "y", ← intField entity "z"⟩
    if p.x/16 != cx || p.z/16 != cz then throw "Chest outside owning Minecraft chunk"
    let key := (p.x,p.y,p.z)
    if seen.contains key then throw "Duplicate Minecraft chest entity"
    seen := seen.insert key
    let kind := if dispenser then "dispenser" else "chest"
    if world.get p != (if dispenser then .dispenser else .chest) then
      reports := note reports s!"{kind} entity without {kind} terrain; contents skipped"
      continue
    if (entity.field "LootTable").isSome then reports := note reports s!"unresolved {kind} loot table"
    let locked := match entity.field "Lock" <|> entity.field "lock" with
      | none => false
      | some (.string key) => !key.isEmpty
      | some (.compound fields) => !fields.isEmpty
      | _ => true
    if locked then reports := note reports s!"{kind} lock omitted"
    if (entity.field "CustomName").isSome then reports := note reports s!"custom {kind} name omitted"
    let (slots,notes) ← readSlots kind (if dispenser then 9 else Chests.size) entity version reports
    reports := notes
    if slots.any (fun cell => cell.count > 0) then table := table.push (p,slots)
  return (table,reports)

private def timer (entity : Nbt.Tag) (old current : String) (defaultValue : Nat) : Except String Nat := do
  let some field := entity.field current <|> entity.field old | return defaultValue
  let some n := field.int? | throw s!"Invalid Minecraft furnace timer {current}"
  if n < 0 then throw s!"Negative Minecraft furnace timer {current}"
  return n.toNat

def readFurnaces (world : World) (root : Nbt.Tag) (cx cz : Int) (initial : Furnaces.Table) (tally : Tally) :
    Except String (Furnaces.Table × Tally) := do
  let data := (root.field "Level").getD root
  let some entities := data.field "block_entities" <|> data.field "TileEntities" | return (initial,tally)
  let some raw := entities.array? | throw "Invalid block entity list"
  let version := ((root.field "DataVersion").bind Nbt.Tag.int?).getD 0
  let mut table := initial
  let mut reports := tally
  let mut seen : Std.HashSet (Int × Int × Int) := ∅
  for entity in raw do
    let id := ((entity.field "id").bind Nbt.Tag.str?).getD ""
    unless ["Furnace","furnace","minecraft:furnace"].contains id do continue
    let p : Pos := ⟨← intField entity "x", ← intField entity "y", ← intField entity "z"⟩
    if p.x/16 != cx || p.z/16 != cz then throw "Furnace outside owning Minecraft chunk"
    let key := (p.x,p.y,p.z)
    if seen.contains key then throw "Duplicate Minecraft furnace entity"
    seen := seen.insert key
    if world.get p != .furnace then
      reports := note reports "furnace entity without furnace terrain; contents skipped"
      continue
    let (slots,notes) ← readSlots "furnace" 3 entity version reports
    reports := notes
    let base : Furnaces.State := {input := slots[0]!,fuel := slots[1]!,output := slots[2]!}
    let remain := (← timer entity "BurnTime" "lit_time_remaining" 0)*5/2
    let fuelTotal := (← timer entity "lit_total_time" "lit_total_time" 0)*5/2
    let cook := ← timer entity "CookTime" "cooking_time_spent" 0
    let total := ← timer entity "CookTimeTotal" "cooking_total_time" 200
    if cook > 0 && (total == 0 || cook ≥ total) then throw "Invalid Minecraft furnace cooking progress"
    let heat := min remain 4000
    if remain > heat then reports := note reports "furnace remaining heat clipped to supported fuel"
    let hint := if fuelTotal == 0 then Furnaces.fuelTime base.fuel.name else fuelTotal
    let capacity := if heat == 0 then 0 else if heat ≤ hint && Furnaces.heatCapacities.contains hint then hint else 4000
    if heat > 0 && fuelTotal != capacity then reports := note reports "furnace fuel duration inferred or normalized"
    let progress := if Furnaces.canCook base then cook*Furnaces.duration base.input.name/total else 0
    if cook > 0 && !Furnaces.canCook base then reports := note reports "unsupported furnace recipe progress skipped"
    if (entity.field "RecipesUsed").any (fun t => match t with | .compound a => !a.isEmpty | _ => false) then
      reports := note reports "furnace recipe experience omitted"
    let state := {base with cook := progress,burn := heat,burnTotal := capacity}
    if !Furnaces.valid state then throw "Unsupported Minecraft furnace state"
    if state != {} then table := table.push (p,state)
  return (table,reports)

end Voxel.Minecraft.ChestImport
