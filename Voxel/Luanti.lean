import Voxel.World

namespace Voxel

def nodeName : Block → String
  | .snowLayer _ => "default:snow"
  | .flora f => f.node
  | .air => "air"
  | .grass => "default:dirt_with_grass"
  | .dirt => "default:dirt"
  | .stone => "default:stone" | .cobble => "default:cobble"
  | .wood => "default:tree"
  | .leaves => "default:leaves"
  | .spruceWood => "default:pine_tree" | .birchWood => "default:aspen_tree"
  | .spruceLeaves => "default:pine_needles" | .birchLeaves => "default:aspen_leaves"
  | .planks => "default:wood"
  | .bedrock => "default:obsidian"
  | .workbench => "overworld:workbench"
  | .dispenser => "redstone:dispenser"
  | .chest => "default:chest"
  | .ice => "default:ice"
  | .ironBlock => "default:steelblock" | .goldBlock => "default:goldblock" | .diamondBlock => "default:diamondblock"
  | .mossyCobble => "default:mossycobble" | .skeletonSpawner => "overworld:skeleton_spawner"
  | .zombieSpawner => "overworld:zombie_spawner" | .spiderSpawner => "overworld:spider_spawner"
  | .fire => "fire:basic_flame"
  | .glowstone => "overworld:glowstone" | .soulSand => "overworld:soul_sand"
  | .obsidian => "default:obsidian" | .netherrack => "overworld:netherrack" | .gravel => "default:gravel"
  | .lava => "default:lava_source" | .lavaFlow .. => "default:lava_flowing"
  | .diamondOre => "default:stone_with_diamond"
  | .goldOre => "default:stone_with_gold"
  | .redstoneOre => "redstone:ore"
  | .ironOre => "default:stone_with_iron" | .coalOre => "default:stone_with_coal"
  | .furnace => "default:furnace" | .farmland => "farming:soil"
  | .water => "default:water_source"
  | .flowing .. => "default:water_flowing"
  | .sand => "default:sand" | .sandstone => "default:sandstone" | .glass => "default:glass"
  | .bricks => "default:brick" | .lapisOre => "overworld:lapis_ore" | .clay => "default:clay" | .wool => "wool:white"

def nodeParam2 : Block → Nat
  | .flowing level falling | .lavaFlow level falling => 7-level.val + (if falling then 8 else 0)
  | _ => 0

def schematic (w : World) (origin : Pos) (nx ny nz : Nat) : String := Id.run do
  let mut rows := #["return {size={" ++ s!"x={nx},y={ny},z={nz}" ++ "},data={"]
  for z in [:nz] do
    for y in [:ny] do
      let mut row := ""
      for x in [:nx] do
        let p : Pos := ⟨origin.x + x, origin.y + y, origin.z + z⟩
        let b := w.get p
        let param := match b with
          | .flowing .. => ",param2=" ++ toString (nodeParam2 b)
          | _ => ""
        row := row ++ "{name=\"" ++ nodeName b ++ "\"" ++ param ++ "},"
      rows := rows.push row
  return String.intercalate "\n" (rows.push "}}\n").toList

end Voxel
