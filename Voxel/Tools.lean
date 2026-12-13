import Voxel.World
import Voxel.FishItems

namespace Voxel.Tools

inductive Kind where | pick | axe | sword | hoe | shovel deriving BEq, Repr, Inhabited
inductive Material where | wood | stone | steel | diamond | gold deriving BEq, Repr, Inhabited

def identify : String → Option (Kind × Material)
  | "default:shovel_wood" => some (.shovel,.wood)
  | "default:shovel_stone" => some (.shovel,.stone)
  | "default:shovel_steel" => some (.shovel,.steel)
  | "default:shovel_diamond" => some (.shovel,.diamond)
  | "default:shovel_gold" => some (.shovel,.gold)
  | "default:pick_wood" => some (.pick,.wood)
  | "default:pick_stone" => some (.pick,.stone)
  | "default:pick_steel" => some (.pick,.steel)
  | "default:pick_diamond" => some (.pick,.diamond)
  | "default:pick_gold" => some (.pick,.gold)
  | "default:axe_wood" => some (.axe,.wood)
  | "default:axe_stone" => some (.axe,.stone)
  | "default:axe_steel" => some (.axe,.steel)
  | "default:axe_diamond" => some (.axe,.diamond)
  | "default:axe_gold" => some (.axe,.gold)
  | "default:sword_wood" => some (.sword,.wood)
  | "default:sword_stone" => some (.sword,.stone)
  | "default:sword_steel" => some (.sword,.steel)
  | "default:sword_diamond" => some (.sword,.diamond)
  | "default:sword_gold" => some (.sword,.gold)
  | "farming:hoe_wood" => some (.hoe,.wood)
  | "farming:hoe_stone" => some (.hoe,.stone)
  | "farming:hoe_steel" => some (.hoe,.steel)
  | "farming:hoe_diamond" => some (.hoe,.diamond)
  | "farming:hoe_gold" => some (.hoe,.gold)
  | _ => none

def isHoe (name : String) := (identify name).any (fun v => v.1 == .hoe)

def durability (name : String) : Nat :=
  if name == "overworld:flint_and_steel" || name == Fishing.rod then 65 else
  if name == "overworld:shears" then 239 else
  match identify name with
  | some (_, .wood) => 60
  | some (_, .stone) => 132
  | some (_, .steel) => 251
  | some (_, .diamond) => 1562
  | some (_, .gold) => 33
  | none => 0

def melee (name : String) : Nat :=
  if name == "overworld:shears" then 1 else
  match identify name with
  | some (kind,material) =>
    let bonus := match material with | .wood | .gold => 0 | .stone => 1 | .steel => 2 | .diamond => 3
    match kind with
    | .hoe => 1 | .shovel => 1+bonus | .pick => 2+bonus | .axe => 3+bonus | .sword => 4+2*bonus
  | none => 1

def playerMelee (name : String) (vy : Int) : Nat := melee name + (if vy < 0 then 1 else 0)

def digWear (name : String) : Nat := match identify name with
  | some (.sword,_) => 2 | some (.pick,_) | some (.axe,_) | some (.shovel,_) => 1 | _ => 0

def blockWear (name : String) (b : Block) : Nat :=
  if name == "overworld:shears" && b.isLeaves then 1 else digWear name

def combatWear (name : String) : Nat := match identify name with
  | some (.sword,_) => 1 | some (.pick,_) | some (.axe,_) | some (.shovel,_) => 2 | _ => 0

def harvests (name : String) (b : Block) : Bool :=
  let tool := identify name
  match b with
  | .snowLayer _ => tool.any (fun k => k.1 == .shovel)
  | .obsidian => tool == some (.pick,.diamond)
  | .netherrack | .glowstone => tool.any (fun k => k.1 == .pick)
  | .lava | .lavaFlow .. | .air | .bedrock | .water | .flowing .. => false
  | .goldBlock | .diamondBlock | .diamondOre | .redstoneOre | .goldOre => tool == some (.pick,.steel) || tool == some (.pick,.diamond)
  | .lapisOre | .ironBlock | .ironOre => tool == some (.pick,.stone) || tool == some (.pick,.steel) || tool == some (.pick,.diamond)
  | .stone | .cobble | .mossyCobble | .skeletonSpawner | .zombieSpawner | .spiderSpawner | .coalOre | .furnace | .dispenser | .sandstone | .bricks => tool.any (fun k => k.1 == .pick)
  | _ => true

private def hardness : Block → Option Float32
  | .snowLayer _ => some 0.1
  | .flora f => some (if f.id == 81 then 0.4 else if f.id == 86 then 1 else 0)
  | .leaves | .spruceLeaves | .birchLeaves => some 0.2 | .dirt => some 0.5 | .grass | .farmland => some 0.6
  | .stone => some 1.5 | .wood | .spruceWood | .birchWood | .planks | .cobble => some 2
  | .workbench | .chest => some 2.5 | .lapisOre | .ironOre | .coalOre | .redstoneOre | .goldOre | .diamondOre => some 3
  | .ironBlock | .diamondBlock => some 5 | .goldBlock => some 3
  | .mossyCobble => some 2 | .skeletonSpawner | .zombieSpawner | .spiderSpawner => some 5
  | .glowstone => some 0.3 | .soulSand => some 0.5
  | .ice => some 0.5
  | .obsidian => some 10 | .netherrack => some 0.4 | .gravel => some 0.6
  | .furnace | .dispenser => some 3.5
  | .sand => some 0.5 | .clay => some 0.6 | .glass => some 0.3 | .sandstone => some 0.8 | .bricks => some 2 | .wool => some 0.8
  | _ => none

private def strength (name : String) (b : Block) : Float32 :=
  if name == "overworld:shears" && b.isLeaves then 15 else
  if name == "overworld:shears" && b == .wool then 5 else
  match identify name with
  | none | some (.hoe,_) => 1
  | some (.sword,_) => 1.5
  | some (kind,mat) =>
    let effective := match kind,b with
      | .shovel,.snowLayer _ | .shovel,.dirt | .shovel,.grass | .shovel,.farmland => true
      | .axe,.wood | .axe,.spruceWood | .axe,.birchWood | .axe,.planks | .axe,.chest => true
      | .pick,.netherrack | .shovel,.gravel | .shovel,.sand | .shovel,.clay => true
      | .pick,.sandstone | .pick,.bricks | .pick,.ice => true
      | .pick,.lapisOre | .pick,.ironBlock | .pick,.goldBlock | .pick,.diamondBlock => true
      | .pick,.mossyCobble | .pick,.stone | .pick,.cobble | .pick,.ironOre | .pick,.coalOre | .pick,.goldOre | .pick,.diamondOre => true
      | _,_ => false
    if effective then match mat with | .wood => 2 | .stone => 4 | .steel => 6 | .diamond => 8 | .gold => 12 else 1

def digStrength (name : String) (b : Block) (submerged airborne : Bool) : Option Float32 := do
  let hard ← hardness b
  let speed := strength name b
  let wet := if submerged then speed/5 else speed
  let adjusted := if airborne then wet/5 else wet
  return if harvests name b then adjusted/hard/30 else 1/hard/100

def addTicks (progress damage : Float32) : Nat → Float32
  | 0 => progress
  | n+1 =>
    let next := progress+damage
    if next ≥ 1 then next else addTicks next damage n

private def countTicks (damage : Float32) : Nat → Float32 → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,progress,n =>
    let next := addTicks progress damage 1
    if next ≥ 1 then some (n+1) else countTicks damage fuel next (n+1)

def digTicks (name : String) (b : Block) (submerged airborne : Bool) : Option Nat := do
  countTicks (← digStrength name b submerged airborne) 8000 0 0

end Voxel.Tools
