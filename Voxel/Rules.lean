import Voxel.World

namespace Voxel

structure Inventory where
  fire : Nat := 0
  air : Nat := 0
  grass : Nat := 0
  dirt : Nat := 0
  stone : Nat := 0
  wood : Nat := 0
  leaves : Nat := 0
  planks : Nat := 0
  bedrock : Nat := 0
  dispenser : Nat := 0
  chest : Nat := 0
  ironOre : Nat := 0
  coalOre : Nat := 0
  workbench : Nat := 0
  furnace : Nat := 0
  redstoneOre : Nat := 0
  cobble : Nat := 0
  goldOre : Nat := 0
  diamondOre : Nat := 0
  ironBlock : Nat := 0
  goldBlock : Nat := 0
  diamondBlock : Nat := 0
  obsidian : Nat := 0
  netherrack : Nat := 0
  gravel : Nat := 0
  glowstone : Nat := 0
  soulSand : Nat := 0
  sand : Nat := 0
  sandstone : Nat := 0
  glass : Nat := 0
  bricks : Nat := 0
  lapisOre : Nat := 0
  clay : Nat := 0
  wool : Nat := 0
  mossyCobble : Nat := 0
  skeletonSpawner : Nat := 0
  zombieSpawner : Nat := 0
  spiderSpawner : Nat := 0
  ice : Nat := 0
  snowLayers : Std.HashMap (Fin 8) Nat := ∅
  flora : Std.HashMap Flora Nat := ∅
  spruceWood : Nat := 0
  birchWood : Nat := 0
  spruceLeaves : Nat := 0
  birchLeaves : Nat := 0
  deriving Repr, Inhabited

def Inventory.count (i : Inventory) : Block → Nat
  | .snowLayer n => i.snowLayers.getD n 0
  | .flora f => i.flora.getD f 0
  | .fire => i.fire
  | .air => i.air
  | .grass => i.grass
  | .dirt => i.dirt
  | .stone => i.stone
  | .cobble => i.cobble
  | .wood => i.wood
  | .leaves => i.leaves
  | .planks => i.planks
  | .bedrock => i.bedrock
  | .dispenser => i.dispenser
  | .chest => i.chest
  | .mossyCobble => i.mossyCobble
  | .skeletonSpawner => i.skeletonSpawner
  | .zombieSpawner => i.zombieSpawner
  | .spiderSpawner => i.spiderSpawner
  | .glowstone => i.glowstone | .soulSand => i.soulSand
  | .sand => i.sand | .sandstone => i.sandstone | .glass => i.glass | .bricks => i.bricks | .lapisOre => i.lapisOre | .clay => i.clay | .wool => i.wool | .ice => i.ice
  | .obsidian => i.obsidian | .netherrack => i.netherrack | .gravel => i.gravel
  | .ironBlock => i.ironBlock | .goldBlock => i.goldBlock | .diamondBlock => i.diamondBlock
  | .ironOre => i.ironOre | .coalOre => i.coalOre | .furnace => i.furnace | .redstoneOre => i.redstoneOre | .diamondOre => i.diamondOre | .goldOre => i.goldOre | .workbench => i.workbench
  | .spruceWood => i.spruceWood | .birchWood => i.birchWood
  | .spruceLeaves => i.spruceLeaves | .birchLeaves => i.birchLeaves
  | .water | .flowing .. | .lava | .lavaFlow .. | .farmland => 0

theorem Inventory.liquid_count (i : Inventory) (b : Block) (water : b.isLiquid = true) : i.count b = 0 := by
  cases b <;> simp_all [Block.isLiquid,Block.isWater,Block.isLava,Inventory.count]

instance : CoeFun Inventory (fun _ => Block → Nat) := ⟨Inventory.count⟩

def Inventory.set (i : Inventory) (b : Block) (n : Nat) : Inventory :=
  match b with
  | .snowLayer m => {i with snowLayers := i.snowLayers.insert m n}
  | .flora f => {i with flora := i.flora.insert f n}
  | .fire => {i with fire := n}
  | .air => {i with air := n}
  | .grass => {i with grass := n}
  | .dirt => {i with dirt := n}
  | .stone => {i with stone := n}
  | .cobble => {i with cobble := n}
  | .wood => {i with wood := n}
  | .leaves => {i with leaves := n}
  | .planks => {i with planks := n}
  | .bedrock => {i with bedrock := n}
  | .dispenser => {i with dispenser := n}
  | .chest => {i with chest := n}
  | .ironOre => {i with ironOre := n}
  | .coalOre => {i with coalOre := n}
  | .workbench => {i with workbench := n}
  | .furnace => {i with furnace := n}
  | .redstoneOre => {i with redstoneOre := n}
  | .ironBlock => {i with ironBlock := n}
  | .goldBlock => {i with goldBlock := n}
  | .obsidian => {i with obsidian := n}
  | .mossyCobble => {i with mossyCobble := n}
  | .skeletonSpawner => {i with skeletonSpawner := n}
  | .zombieSpawner => {i with zombieSpawner := n}
  | .spiderSpawner => {i with spiderSpawner := n}
  | .glowstone => {i with glowstone := n}
  | .soulSand => {i with soulSand := n}
  | .netherrack => {i with netherrack := n}
  | .gravel => {i with gravel := n}
  | .ice => {i with ice := n}
  | .diamondBlock => {i with diamondBlock := n}
  | .goldOre => {i with goldOre := n}
  | .diamondOre => {i with diamondOre := n}
  | .sand => {i with sand := n} | .sandstone => {i with sandstone := n} | .glass => {i with glass := n}
  | .bricks => {i with bricks := n} | .lapisOre => {i with lapisOre := n} | .clay => {i with clay := n} | .wool => {i with wool := n}
  | .spruceWood => {i with spruceWood := n} | .birchWood => {i with birchWood := n}
  | .spruceLeaves => {i with spruceLeaves := n} | .birchLeaves => {i with birchLeaves := n}
  | .water | .flowing .. | .lava | .lavaFlow .. | .farmland => i

set_option maxHeartbeats 2000000 in
@[simp] theorem Inventory.count_set (i : Inventory) (b q : Block) (n : Nat) :
    (i.set b n).count q = if q = b ∧ b.isLiquid = false ∧ b ≠ .farmland then n else i.count q := by
  cases b <;> cases q <;> simp [Inventory.set,Inventory.count,Block.isLiquid,Block.isWater,Block.isLava,Std.HashMap.getD_insert]
  all_goals
    rename_i a b
    by_cases eq : a = b
    · subst b; simp
    · simp [eq,Ne.symm eq]

structure Game where
  world : World
  inventory : Inventory := {}
  mined : Nat := 0
  placed : Nat := 0
  crafted : Nat := 0

def Game.initial : Game := {world := World.empty}

inductive Action
  | mine (p : Pos)
  | place (p : Pos) (b : Block)
  | craft
  deriving Repr

def portable : Block → Bool
  | .fire | .air | .bedrock | .water | .flowing .. | .lava | .lavaFlow .. | .farmland => false
  | _ => true

theorem portable_dry (b : Block) (h : portable b = true) : b.isLiquid = false := by
  cases b <;> simp_all [portable,Block.isLiquid,Block.isWater,Block.isLava]

theorem portable_not_farmland (b : Block) (h : portable b = true) : b ≠ .farmland := by
  intro eq; subst b; cases h

def Block.minedBlock : Block → Block
  | .farmland | .grass => .dirt
  | .stone => .cobble
  | other => other

def step (s : Game) : Action → Game
  | .mine p =>
    let b := (s.world.get p).minedBlock
    if portable b then
      let remaining : Block := if b == .ice && s.world.get {p with y := p.y-1} != .air then .water else .air
      {s with world := s.world.set p remaining,
              inventory := s.inventory.set b (s.inventory b + (if b.isSpawner || b == .ice then 0 else 1)), mined := s.mined + 1}
    else s
  | .place p b =>
    if portable b && ((s.world.get p).passable || (s.world.get p).isSnow) && s.inventory b > 0 then
      {s with world := s.world.set p b,
              inventory := s.inventory.set b (s.inventory b - 1), placed := s.placed + 1}
    else s
  | .craft =>
    if s.inventory.wood > 0 then
      {s with inventory := {s.inventory with wood := s.inventory.wood - 1,
                                             planks := s.inventory.planks + 4},
              crafted := s.crafted + 1}
    else s

theorem mine_stone_cobble (s : Game) (p : Pos) (stone : s.world.get p = .stone) :
    (step s (.mine p)).inventory.cobble = s.inventory.cobble + 1 ∧
    (step s (.mine p)).inventory.stone = s.inventory.stone := by
  simp [step, stone, Block.minedBlock, Block.isSpawner, portable, Inventory.set, Inventory.count]

def run (s : Game) : List Action → Game
  | [] => s
  | a :: rest => run (step s a) rest

inductive Achievement
  | firstMine | firstBuild | carpenter
  deriving Repr, DecidableEq

def progress (s : Game) : Achievement → Nat
  | .firstMine => s.mined
  | .firstBuild => s.placed
  | .carpenter => s.crafted

def unlocked (s : Game) (a : Achievement) : Bool := 0 < progress s a

theorem progress_step (s : Game) (a : Action) (k : Achievement) :
    progress s k ≤ progress (step s a) k := by
  cases a <;> cases k <;> simp only [step] <;> split <;> simp [progress]

theorem progress_run (s : Game) (as : List Action) (k : Achievement) :
    progress s k ≤ progress (run s as) k := by
  induction as generalizing s with
  | nil => exact Nat.le_refl _
  | cons a as ih => exact Nat.le_trans (progress_step s a k) (ih (step s a))

theorem achievement_persists (s : Game) (as : List Action) (k : Achievement)
    (h : unlocked s k = true) : unlocked (run s as) k = true := by
  simp [unlocked] at h ⊢
  exact Nat.lt_of_lt_of_le h (progress_run s as k)

theorem mine_bedrock (s : Game) (p : Pos) (h : s.world.get p = .bedrock) :
    step s (.mine p) = s := by simp [step, h, portable,Block.minedBlock]

theorem place_empty_stack (s : Game) (p : Pos) (b : Block) (h : s.inventory b = 0) :
    step s (.place p b) = s := by simp [step, h]

theorem craft_cost (s : Game) (h : 0 < s.inventory.wood) :
    (step s .craft).inventory.wood + 1 = s.inventory.wood ∧
    (step s .craft).inventory.planks = s.inventory.planks + 4 := by
  simp [step, h] <;> omega

end Voxel
