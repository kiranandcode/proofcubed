import Voxel.Session

namespace Voxel.FieldDomains

def blocks : List Block :=
  [.air,.grass,.dirt,.stone,.wood,.leaves,.planks,.bedrock,.chest,.cobble,.ironOre,
   .coalOre,.furnace,.farmland,.redstoneOre,.goldOre,.workbench,.diamondOre,.ironBlock,.goldBlock,.diamondBlock,.obsidian,.netherrack,.gravel,.glowstone,.soulSand,.mossyCobble,.skeletonSpawner,.zombieSpawner,.spiderSpawner,.water,.lava,
   .sand,.sandstone,.glass,.bricks,.clay,.wool,.ice,.dispenser, .lapisOre,.fire,.spruceWood,.birchWood,.spruceLeaves,.birchLeaves] ++
    (List.finRange 8).map Block.snowLayer ++
    Flora.all.map Block.flora ++
    (List.finRange 8).flatMap fun i => [.flowing i false,.flowing i true,.lavaFlow i false,.lavaFlow i true]

theorem blocks_complete (b : Block) : b ∈ blocks := by
  cases b <;> simp [blocks,Flora.all]
  case flora f => cases f <;> simp
  all_goals rename_i n f; cases f <;> simp

def creatures : List DeathPose.Kind := [.walker,.pig,.cow,.skeleton,.spider,.sheep]

theorem creatures_complete (k : DeathPose.Kind) : k ∈ creatures := by
  cases k <;> simp [creatures]

theorem passable_iff (b : Block) : b.passable = true ↔ b = .air ∨ b.isLiquid = true ∨ b.crossedPlant = true ∨ b.thinSnow = true ∨ b = .fire := by
  cases b <;> simp [Block.passable,Block.isLiquid,Block.isWater,Block.isLava,Block.crossedPlant,Block.thinSnow]

def advance : Nat → Option DeathPose.Pose → Option DeathPose.Pose
  | 0, p => p
  | n+1, p => (advance n p).bind DeathPose.step

theorem death_duration (k : DeathPose.Kind) (b : Physics.Body) (yaw : Int) (n : Nat) :
    advance n (some (DeathPose.start k b yaw)) =
      if n < DeathPose.lifetime then some {DeathPose.start k b yaw with age := n} else none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance,ih]
    by_cases live : n < DeathPose.lifetime
    · simp [live,DeathPose.step]
    · have ended : ¬ n+1 < DeathPose.lifetime := by omega
      simp [live,ended]

end Voxel.FieldDomains
