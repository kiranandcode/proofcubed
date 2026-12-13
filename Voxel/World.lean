import Voxel.Flora
import Voxel.RandomTick
import Voxel.OverworldTerrain
import Voxel.NetherTerrain

namespace Voxel

inductive Block where
  | air | grass | dirt | stone | wood | leaves | planks | bedrock | chest
  | cobble | ironOre | coalOre | furnace | farmland | redstoneOre | goldOre | workbench | diamondOre
  | water
  | flowing (level : Fin 8) (falling : Bool)
  | ironBlock | goldBlock | diamondBlock | obsidian | netherrack | gravel
  | mossyCobble | skeletonSpawner | zombieSpawner | spiderSpawner
  | soulSand | glowstone
  | lava | lavaFlow (level : Fin 8) (falling : Bool)
  | sand | sandstone | glass | bricks | clay | wool | ice
  | fire
  | dispenser | lapisOre

  | spruceWood | birchWood | spruceLeaves | birchLeaves
  | snowLayer (dataVal : Fin 8)
  | flora (kind : Flora)
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited, Hashable

def Block.isLog : Block → Bool
  | .wood | .spruceWood | .birchWood => true
  | _ => false

def Block.isLeaves : Block → Bool
  | .leaves | .spruceLeaves | .birchLeaves => true
  | _ => false

def Block.isWater : Block → Bool
  | .water | .flowing .. => true
  | _ => false

def Block.isLava : Block → Bool
  | .lava | .lavaFlow .. => true
  | _ => false

def Block.supportsSnow (b : Block) : Bool :=
  match b with
  | .air | .water | .flowing .. | .lava | .lavaFlow .. | .glass | .ice | .farmland
  | .snowLayer _ | .zombieSpawner | .skeletonSpawner | .spiderSpawner => false
  | .flora plant => plant.id == 86
  | _ => true

def Block.lavaNinths : Block → Nat
  | .lava => 8
  | .lavaFlow _ true => 9
  | .lavaFlow level false => 8-level.val
  | _ => 0

def Block.isSnow : Block → Bool
  | .snowLayer _ => true
  | _ => false

def Block.seeThrough (b : Block) : Bool := b.isLeaves || b == .glass || b == .ice || b.isSnow

def Block.falls (b : Block) : Bool := b == .sand || b == .gravel

def Block.isSpawner : Block → Bool
  | .skeletonSpawner | .zombieSpawner | .spiderSpawner => true
  | _ => false

def Block.isLavaSource : Block → Bool
  | .lava => true
  | .lavaFlow n false => n.val == 0
  | _ => false

def Block.isLiquid (b : Block) : Bool := b.isWater || b.isLava

def Block.crossedPlant : Block → Bool
  | .flora f => f.crossed
  | _ => false

def Block.snowHeight (m : Fin 8) : Nat := (m.val+1)*125

def Block.thinSnow : Block → Bool
  | .snowLayer n => n.val < 3
  | _ => false

def Block.passable (b : Block) : Bool := b == .air || b.isLiquid || b.crossedPlant || b.thinSnow || b == .fire

def Block.waterHeight : Block → Int
  | .water => 875
  | .flowing _ true => 1000
  | .flowing level false => max 125 (875 - 125*(level.val : Int))
  | _ => 0

def surface (x z : Int) : Int :=
  let ridgeX := (x % 30 - 15).natAbs
  let ridgeZ := ((z + 5) % 26 - 13).natAbs
  Int.ofNat ((ridgeX + ridgeZ) / 5) - 1

private def treeAt (p : Pos) : Block :=
  let cx := p.x / 12
  let cz := p.z / 12
  let tx := 12 * cx + 4 + (cx * 7 + cz * 11) % 4
  let tz := 12 * cz + 4 + (cx * 13 + cz * 5) % 4
  let dx := (p.x - tx).natAbs
  let dz := (p.z - tz).natAbs
  if dx > 2 || dz > 2 then .air else
    let dy := p.y - surface tx tz
    if dx == 0 && dz == 0 && dy >= 1 && dy <= 4 then .wood
    else if dy >= 3 && dy <= 5 && dx + dz <= (if dy == 5 then 2 else 3) then .leaves
    else .air

def terrain (p : Pos) : Block :=
  if p.y ≤ -8 then .bedrock
  else if p.y > 9 then .air
  else
    let h := surface p.x p.z
    if p.y < h - 2 then .stone
    else if p.y < h then .dirt
    else if p.y == h then .grass
    else treeAt p

abbrev ChunkKey := Int × Int × Int
abbrev Chunk := Std.HashMap Int Block

def Pos.chunk (p : Pos) : ChunkKey := (p.x / 16, p.y / 16, p.z / 16)

def Pos.offset (p : Pos) : Int :=
  256 * (p.z % 16) + 16 * (p.y % 16) + p.x % 16

def unpack (k : ChunkKey) (i : Int) : Pos :=
  ⟨16*k.1 + i%16, 16*k.2.1 + i/16%16, 16*k.2.2 + i/256⟩

theorem Pos.offset_bounds (p : Pos) : 0 ≤ p.offset ∧ p.offset < 4096 := by
  unfold Pos.offset
  omega

theorem Pos.address_injective {p q : Pos} (hc : p.chunk = q.chunk)
    (hi : p.offset = q.offset) : p = q := by
  rcases p with ⟨x, y, z⟩
  rcases q with ⟨u, v, w⟩
  simp only [Pos.chunk, Prod.mk.injEq] at hc
  rcases hc with ⟨hx, hy, hz⟩
  simp only [Pos.offset] at hi
  have ez : z % 16 = w % 16 := by omega
  have ey : y % 16 = v % 16 := by omega
  have ex : x % 16 = u % 16 := by omega
  congr 1 <;> omega

inductive Generator where
  | legacy | overworld (seed : Nat) | nether (seed : Nat) | netherDeposits (seed : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def Generator.isNether : Generator → Bool
  | .nether _ | .netherDeposits _ => true
  | _ => false

structure World where
  chunks : Std.HashMap ChunkKey Chunk
  generator : Generator := .legacy
  leafDecay : Std.HashSet (Int × Int × Int) := ∅

  snowCells : RandomTick.Active := ∅
  betaStill : Std.HashSet (Int × Int × Int) := ∅

namespace World

def generated (g : Generator) : World := {chunks := ∅, generator := g}

def empty : World := generated .legacy

def spawnFor (g : Generator) : Pos :=
  match g with
  | .legacy | .overworld _ => ⟨4,surface 4 3+1,3⟩
  | .nether seed | .netherDeposits seed => ⟨4,NetherTerrain.spawnY seed 4 3,3⟩

def surfaceHeight (w : World) (x z : Int) : Int :=
  match w.generator with
  | .legacy => surface x z
  | .overworld seed => OverworldTerrain.height seed x z
  | .nether seed | .netherDeposits seed => NetherTerrain.spawnY seed x z-1

def ceiling (w : World) : Int :=
  match w.generator with | .legacy => 9 | .overworld _ => 36 | .nether _ | .netherDeposits _ => 127

def floorLevel (w : World) : Int :=
  match w.generator with | .legacy => -8 | .overworld _ => -32 | .nether _ | .netherDeposits _ => 0

private def overworldBlock : OverworldTerrain.Material → Block
  | .air => .air | .grass => .grass | .dirt => .dirt | .stone => .stone | .trunk => .wood
  | .leaves => .leaves | .gravel => .gravel | .bedrock => .bedrock | .lava => .lava
  | .coal => .coalOre | .iron => .ironOre | .redstone => .redstoneOre | .gold => .goldOre | .diamond => .diamondOre

private def netherBlock : NetherTerrain.Material → Block
  | .air => .air | .bedrock => .bedrock | .netherrack => .netherrack | .lava => .lava
  | .glowstone => .glowstone | .soulSand => .soulSand

private def betaBlock : UInt8 → Block
  | 1 => .stone | 2 => .grass | 3 => .dirt | 7 => .bedrock | 8 | 9 => .water
  | 10 => .lavaFlow 0 false | 11 => .lava | 12 => .sand | 13 => .gravel | 24 => .sandstone | 79 => .ice
  | _ => .air

structure Column where
  sample : Int → Block
  deriving Inhabited

instance : CoeFun Column (fun _ => Int → Block) := ⟨Column.sample⟩

def baseColumn (w : World) (x z : Int) : Column :=
  match w.generator with
  | .legacy => ⟨fun y => terrain ⟨x,y,z⟩⟩
  | .nether seed =>
    let sample := NetherTerrain.column seed x z
    ⟨fun y => netherBlock (sample y)⟩
  | .netherDeposits seed =>
    let c := NetherTerrain.deposits seed x z
    ⟨fun y => netherBlock (c.sample y)⟩
  | .overworld seed =>
    let c := OverworldTerrain.column seed x z
    let starter := max x.natAbs z.natAbs ≤ 13
    ⟨fun y => if starter && y > -8 then terrain ⟨x,y,z⟩ else overworldBlock (OverworldTerrain.cell c y)⟩

def baseTerrain (w : World) (p : Pos) : Block := w.baseColumn p.x p.z p.y

instance : Inhabited World := ⟨empty⟩

private def lookup (w : World) (k : ChunkKey) (i : Int) : Option Block :=
  w.chunks[k]?.bind fun c => c[i]?

def get (w : World) (p : Pos) : Block :=
  match lookup w p.chunk p.offset with
  | some b => b
  | none => w.baseTerrain p

def column (w : World) (x z : Int) : Column :=
  let base := w.baseColumn x z
  ⟨fun y =>
    let p : Pos := ⟨x,y,z⟩
    match lookup w p.chunk p.offset with
    | some b => b
    | none => base y⟩

def waterHeightAt (w : World) (p : Pos) : Int :=
  let b := w.get p
  if b.isWater && (w.get {p with y := p.y+1}).isWater then 1000 else b.waterHeight

private def replaceChunk (w : World) (k : ChunkKey) (c : Chunk) : World :=
  if c.isEmpty then {w with chunks := w.chunks.erase k} else {w with chunks := w.chunks.insert k c}

def set (w : World) (p : Pos) (b : Block) : World :=
  let c := w.chunks[p.chunk]?.getD ∅
  let c := if b = w.baseTerrain p then c.erase p.offset else c.insert p.offset b
  let updated := replaceChunk {w with leafDecay := w.leafDecay.erase (p.x,p.y,p.z)} p.chunk c
  let snow := if b.isSnow then w.snowCells.wake p
              else if w.snowCells.contains (RandomTick.column p) then w.snowCells.sleep p else w.snowCells
  {updated with betaStill := w.betaStill.erase (p.x,p.y,p.z), snowCells := snow}

def treeMetadata (w : World) (p : Pos) (b : Block) : UInt8 :=
  let species := match b with
    | .spruceWood | .spruceLeaves => 1
    | .birchWood | .birchLeaves => 2
    | _ => 0
  if b.isLeaves && w.leafDecay.contains (p.x,p.y,p.z) then species + 8 else species

def setPopulationBlock (world : World) (p : Pos) (block : Block)
    (protectedColumn : Int → Int → Bool := fun _ _ => false) (writeMetadata := false) : World := Id.run do
  let old := world.get p
  if old == block && !(writeMetadata && old.isLeaves && world.leafDecay.contains (p.x,p.y,p.z)) then return world
  let w := world.set p block
  let radius : Nat := match old with
    | .wood | .spruceWood | .birchWood => 4
    | _ => if old.isLeaves then 1 else 0
  if radius == 0 then return w
  let mut marks := w.leafDecay
  for dx in [:2*radius+1] do
    for dz in [:2*radius+1] do
      let x := p.x + dx - radius
      let z := p.z + dz - radius
      if protectedColumn (x/16) (z/16) then continue
      let col := w.column x z
      for dy in [:2*radius+1] do
        let y := p.y + dy - radius
        if (x != p.x || y != p.y || z != p.z) && (col y).isLeaves then
          marks := marks.insert (x,y,z)
  return {w with leafDecay := marks}

def withSpawnPond (w : World) : World := Id.run do
  let mut world := w
  for ix in [:13] do
    for iz in [:11] do
      let dx := (ix : Int)-6
      let dz := (iz : Int)-5
      let radius := 3*dx*dx+4*dz*dz
      if radius > 96 then continue
      let x := 1+dx
      let z := -4+dz
      let depth : Nat := if radius ≤ 18 then 3 else if radius ≤ 40 then 2 else if radius ≤ 65 then 1 else 0
      let floor := -(depth : Int)

      for dy in [:4] do world := world.set ⟨x,floor-(dy:Int),z⟩ (if dy == 0 && depth == 0 then .grass else .dirt)
      for level in [:depth] do world := world.set ⟨x,-(level:Int),z⟩ .water
      for dy in [1:10] do world := world.set ⟨x,dy,z⟩ .air

  for n in [:8] do
    let x : Int := -4-(n:Int)
    let floor : Int := if n < 3 then -1 else -3
    let width : Int := if n < 4 then 0 else 1
    for iz in [:5] do
      let dz : Int := (iz:Int)-2
      if dz.natAbs > (width+1).toNat then continue
      let z := -4+dz
      let bank := dz.natAbs > width.toNat || n == 7
      let top := if bank then (if n < 3 then 0 else -1) else floor
      for iy in [:6] do
        let y : Int := (iy:Int)-4
        world := world.set ⟨x,y,z⟩ (if y > top then .air else if y == top && bank then .grass else .dirt)
      for y in [2:10] do world := world.set ⟨x,y,z⟩ .air
  return world

inductive OreKind where
  | coal | iron | redstone | gold | diamond
  deriving Inhabited

def OreKind.block : OreKind → Block
  | .coal => .coalOre | .iron => .ironOre | .redstone => .redstoneOre | .gold => .goldOre | .diamond => .diamondOre

def oreDeposits (home : Pos) (diamonds : Bool := false) : Array (Pos × OreKind) := Id.run do
  let mut deposits := #[]
  for ix in [:5] do
    for iz in [:5] do
      let cx := (ix:Int)-2
      let cz := (iz:Int)-2
      let x := home.x+16*cx+(3*cx+5*cz)%6
      let z := home.z+16*cz+(5*cx+cz)%5
      for (ore,dx,dz,depth) in [(OreKind.coal,2,2,3),(OreKind.iron,5,3,5),(OreKind.redstone,-3,2,6),(OreKind.gold,-1,-4,6)] do
        let bx := x+dx
        let bz := z+dz
        let y := max (-6) (surface bx bz-depth)
        for (ox,oy,oz) in [(0,0,0),(1,0,0),(1,0,1),(2,0,1),(1,-1,1),(0,0,1)] do
          deposits := deposits.push (⟨bx+ox,y+oy,bz+oz⟩,ore)

      if diamonds && (3*cx+cz)%4 == 0 then
        for (dx,dy,dz) in [(0,0,0),(1,0,0),(1,0,1),(1,-1,1)] do
          deposits := deposits.push (⟨x+8+dx,-6+dy,z-5+dz⟩,.diamond)
  return deposits

def exposeOre (w : World) (q : Pos) (kind : OreKind) : World :=
  if (lookup w q.chunk q.offset).isNone && w.baseTerrain q == .stone then w.set q kind.block else w

theorem exposeOre_preserves_edit (w : World) (p : Pos) (ore : OreKind)
    (edited : w.get p ≠ w.baseTerrain p) : w.exposeOre p ore = w := by
  cases h : lookup w p.chunk p.offset with
  | none => simp [get,h] at edited
  | some _ => simp [exposeOre,h]

def withOreVeins (w : World) (home : Pos) (diamonds : Bool := false) : World :=
  (oreDeposits home diamonds).foldl (fun world (q,kind) => world.exposeOre q kind) w

def frontierCell (home : Pos) (i : Fin 4) : Pos :=
  ⟨16*(home.x/16+5)+4+(if i.val == 0 then 0 else 1),
   if i.val == 3 then -7 else -6, home.z+(if i.val ≥ 2 then 1 else 0)⟩

theorem frontier_beyond_import (home : Pos) (i : Fin 4) (center radius : Int)
    (bounded : radius ≤ 2) (spawnInside : center-radius ≤ home.x/16) :
    center+radius < (frontierCell home i).x/16 := by
  unfold frontierCell
  split <;> dsimp <;> omega

def withFrontierDiamonds (w : World) (home : Pos) : World :=
  ([0,1,2,3] : List (Fin 4)).foldl (fun world i => world.exposeOre (frontierCell home i) .diamond) w

@[simp] private theorem lookup_snow_still (w : World) (marks : Std.HashSet (Int × Int × Int)) (snow : RandomTick.Active) (k : ChunkKey) (i : Int) :
    lookup {w with betaStill := marks, snowCells := snow} k i = lookup w k i := rfl
@[simp] private theorem lookup_still (w : World) (marks : Std.HashSet (Int × Int × Int)) (k : ChunkKey) (i : Int) :
    lookup {w with betaStill := marks} k i = lookup w k i := rfl
@[simp] private theorem base_snow_still (w : World) (marks : Std.HashSet (Int × Int × Int)) (snow : RandomTick.Active) (p : Pos) :
    ({w with betaStill := marks, snowCells := snow} : World).baseTerrain p = w.baseTerrain p := rfl
@[simp] private theorem base_still (w : World) (marks : Std.HashSet (Int × Int × Int)) (p : Pos) :
    ({w with betaStill := marks} : World).baseTerrain p = w.baseTerrain p := rfl

private theorem lookup_replace (w : World) (k q : ChunkKey) (c : Chunk) (i : Int) :
    lookup (replaceChunk w k c) q i = if k = q then c[i]? else lookup w q i := by
  by_cases eq : k = q
  · subst q
    by_cases h : c.isEmpty
    · simp [lookup, replaceChunk, h, Std.HashMap.getElem?_of_isEmpty h]
    · simp [lookup, replaceChunk, h]
  · by_cases h : c.isEmpty <;>
      simp [lookup, replaceChunk, h, eq, Std.HashMap.getElem?_erase, Std.HashMap.getElem?_insert]

@[simp] theorem baseTerrain_replace (w : World) (k : ChunkKey) (c : Chunk) (p : Pos) :
    (replaceChunk w k c).baseTerrain p = w.baseTerrain p := by
  unfold replaceChunk
  split <;> rfl

@[simp] theorem get_generated (g : Generator) (p : Pos) : (generated g).get p = (generated g).baseTerrain p := by
  simp [get,generated,lookup]

theorem starter_terrain (seed : Nat) (p : Pos) (near : max p.x.natAbs p.z.natAbs ≤ 13)
    (shallow : -8 < p.y) : (generated (.overworld seed)).get p = terrain p := by
  rw [get_generated]
  simp [baseTerrain,baseColumn,generated,near,shallow,instCoeFunColumnForallIntBlock,Column.sample]

@[simp] theorem get_empty (p : Pos) : get empty p = terrain p := by
  rw [empty,get_generated]
  rfl

@[simp] private theorem baseTerrain_leafDecay (w : World) (marks) (p : Pos) :
    ({w with leafDecay := marks} : World).baseTerrain p = w.baseTerrain p := rfl

@[simp] private theorem lookup_leafDecay (w : World) (marks) (k : ChunkKey) (i : Int) :
    lookup {w with leafDecay := marks} k i = lookup w k i := rfl

@[simp] theorem get_set (w : World) (p : Pos) (b : Block) :
    (w.set p b).get p = b := by
  by_cases h : b = w.baseTerrain p <;> simp [get, set, lookup_replace, h]

theorem get_set_of_ne (w : World) (p q : Pos) (b : Block) (h : p ≠ q) :
    (w.set p b).get q = w.get q := by
  by_cases hc : p.chunk = q.chunk
  · have hi : p.offset ≠ q.offset := fun he => h (Pos.address_injective hc he)
    simp only [get, set, lookup_snow_still, base_snow_still, lookup_still, base_still, lookup_replace, lookup_leafDecay, baseTerrain_leafDecay, hc]
    cases hm : w.chunks[q.chunk]? <;> by_cases hb : b = w.baseTerrain p <;>
      simp [lookup, hi, hm, hb,
        Std.HashMap.getElem?_erase, Std.HashMap.getElem?_insert]
  · simp [get, set, lookup_replace, hc]

theorem exposeOre_passable (w : World) (p q : Pos) (ore : OreKind) :
    ((w.exposeOre q ore).get p).passable = (w.get p).passable := by
  unfold exposeOre
  split
  · rename_i h
    by_cases eq : q = p
    · subst p
      obtain ⟨empty,stone⟩ : lookup w q.chunk q.offset = none ∧ w.baseTerrain q = .stone := by simpa using h
      rw [get_set]
      cases ore <;> simp [get,empty,stone,OreKind.block,Block.passable,Block.isWater] <;> decide
    · rw [get_set_of_ne _ _ _ _ eq]
  · rfl

theorem withOreVeins_passable (w : World) (home p : Pos) :
    ((w.withOreVeins home).get p).passable = (w.get p).passable := by
  have go (xs : List (Pos × OreKind)) (base : World) :
      ((xs.foldl (fun world (q,k) => world.exposeOre q k) base).get p).passable =
        (base.get p).passable := by
    induction xs generalizing base with
    | nil => rfl
    | cons q qs ih => exact (ih _).trans (exposeOre_passable ..)
  simpa [withOreVeins,Array.foldl_toList] using go (oreDeposits home).toList w

end World
end Voxel
