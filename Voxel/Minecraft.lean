import Voxel.Session
import Voxel.CartImport

namespace Voxel.Minecraft
open System

structure Imported where
  world : World
  spawn : Pos
  chunks : Nat
  missing : Nat
  substitutions : Array (String × Nat)
  chests : Chests.Table := #[]
  armour : Array Crafting.Stack := Armour.blank
  furnaces : Furnaces.Table := #[]
  rails : Rails.Layout := {}
  carts : Array Rails.Cart := #[]
  circuitParts : Redstone.Layout := #[]

private inductive RailKind where
  | ordinary | powered | detector
  deriving BEq, Inhabited

private inductive Fixture where
  | rail (kind : RailKind) (shape : Rails.Shape) (on : Bool)
  | floorLever (on : Bool)
  deriving Inhabited

private structure Material where
  block : Block
  note : Option String := none
  fixture : Option Fixture := none
  deriving Inhabited

private def javaFluid (n : Nat) (lava := false) : Block :=
  let level : Fin 8 := ⟨n%8, Nat.mod_lt _ (by decide)⟩
  if lava then (if n == 0 then .lava else .lavaFlow level (n ≥ 8))
  else if n == 0 then .water else .flowing level (n ≥ 8)

private def paletteFluid (state : Option Nbt.Tag) (lava := false) : Except String Material := do
  match state with
  | none => return ⟨javaFluid 0 lava,none,none⟩
  | some (.compound fields) =>
    let some tag := fields.toList.lookup "level" | throw "Missing water level in Minecraft palette"
    let some n := tag.str?.bind String.toNat? | throw "Invalid Minecraft water level"
    if n > 15 then throw "Minecraft water level exceeds 15"
    return ⟨javaFluid n lava, if fields.size > 1 then some "extra liquid properties" else none,none⟩
  | _ => throw "Invalid Minecraft water properties"

private def named (name : String) (states : Bool) : Material := Id.run do
  let n := (name.dropPrefix "minecraft:").toString
  let (block, exact) : Block × Bool := match n with
    | "air" | "cave_air" | "void_air" => (.air,true)
    | "stone" => (.stone,true) | "cobblestone" => (.cobble,true)
    | "iron_block" => (.ironBlock,true) | "gold_block" => (.goldBlock,true) | "diamond_block" => (.diamondBlock,true)
    | "diamond_ore" => (.diamondOre,true) | "deepslate_diamond_ore" => (.diamondOre,false)
    | "gold_ore" => (.goldOre,true) | "deepslate_gold_ore" => (.goldOre,false)
    | "redstone_ore" => (.redstoneOre,true) | "deepslate_redstone_ore" => (.redstoneOre,false)
    | "iron_ore" => (.ironOre,true) | "coal_ore" => (.coalOre,true)
    | "deepslate_iron_ore" => (.ironOre,false) | "deepslate_coal_ore" => (.coalOre,false)
    | "farmland" => (.farmland,true)
    | "crafting_table" => (.workbench,true) | "furnace" => (.furnace,true) | "lit_furnace" => (.furnace,false)
    | "grass_block" => (.grass,true)
    | "dirt" => (.dirt,true)
    | "bedrock" => (.bedrock,true)
    | "ice" => (.ice,true)
    | "dispenser" => (.dispenser,true)
    | "chest" => (.chest,true)
    | "trapped_chest" | "ender_chest" => (.chest,false)
    | "oak_log" => (.wood,true)
    | "oak_leaves" => (.leaves,true)
    | "spruce_log" => (.spruceWood,true) | "birch_log" => (.birchWood,true)
    | "spruce_leaves" => (.spruceLeaves,true) | "birch_leaves" => (.birchLeaves,true)
    | "oak_planks" => (.planks,true)
    | "mossy_cobblestone" => (.mossyCobble,true)
    | "soul_sand" => (.soulSand,true) | "glowstone" => (.glowstone,true)
    | "fire" => (.fire,true)
    | "gravel" => (.gravel,true) | "netherrack" => (.netherrack,true) | "obsidian" => (.obsidian,true)
    | "short_grass" | "grass" => (.flora .tallGrass,true) | "fern" => (.flora .fern,true)
    | "dead_bush" => (.flora .dryBush,true) | "dandelion" => (.flora .dandelion,true)
    | "poppy" => (.flora .rose,false) | "brown_mushroom" => (.flora .brownMushroom,true)
    | "red_mushroom" => (.flora .redMushroom,true) | "sugar_cane" => (.flora .reeds,true)
    | "cactus" => (.flora .cactus,true) | "carved_pumpkin" => (.flora .pumpkinSouth,false)
    | "tall_grass" | "large_fern" | "snow" | "torch" | "vine" => (.air,false)
    | "sand" => (.sand,true) | "sandstone" => (.sandstone,true) | "glass" => (.glass,true)
    | "bricks" => (.bricks,true) | "lapis_ore" => (.lapisOre,true) | "clay" => (.clay,true) | "white_wool" => (.wool,true)
    | "red_sand" => (.sand,false) | "coarse_dirt" | "mud" | "podzol" => (.dirt,false)
    | _ =>
      if n.endsWith "_log" || n.endsWith "_wood" || n.endsWith "_stem" then (.wood,false)
      else if n.endsWith "_leaves" then (.leaves,false)
      else if n.endsWith "_planks" then (.planks,false)
      else if n.endsWith "_sapling" || n.endsWith "_flower" || n.endsWith "_torch" then (.air,false)
      else (.stone,false)
  return ⟨block, if !exact || states then some name else none,none⟩

private def legacyMaterial (id variant : Nat) : Material :=
  if id == 66 then
    if h : variant < 10 then ⟨.air,none,some (.rail .ordinary ⟨variant,h⟩ false)⟩
    else ⟨.air,some s!"legacy:66:{variant}",none⟩
  else if id == 27 || id == 28 then
    if h : variant%8 < 6 then ⟨.air,none,some (.rail (if id == 27 then .powered else .detector) ⟨variant%8,by omega⟩ (variant ≥ 8))⟩
    else ⟨.air,some s!"legacy:{id}:{variant}",none⟩
  else if id == 69 && (variant%8 == 5 || variant%8 == 6) then ⟨.air,none,some (.floorLever (variant ≥ 8))⟩
  else if id == 8 || id == 9 then ⟨javaFluid variant,none,none⟩ else
  if id == 10 || id == 11 then ⟨javaFluid variant true,none,none⟩ else
  if id == 78 then ⟨.snowLayer ⟨variant%8, Nat.mod_lt _ (by decide)⟩, if variant < 8 then none else some "snow metadata high bit",none⟩ else
  if let some f := Flora.ofRaw? id variant then ⟨.flora f,none,none⟩ else

  if (id == 17 || id == 18) && variant % 4 != 3 then
    let block : Block := match id == 17, variant % 4 with
      | true, 1 => .spruceWood | true, 2 => .birchWood | true, _ => .wood
      | false, 1 => .spruceLeaves | false, 2 => .birchLeaves | false, _ => .leaves
    ⟨block, if variant < 4 then none else some s!"legacy:{id}:{variant}",none⟩ else
  let (block, exact) : Block × Bool := match id with
    | 0 => (.air,true) | 1 => (.stone,true) | 2 => (.grass,true) | 3 => (.dirt,true) | 4 => (.cobble,true)
    | 5 => (.planks,true) | 7 => (.bedrock,true) | 17 => (.wood,true) | 18 => (.leaves,true)
    | 60 => (.farmland,true)
    | 42 => (.ironBlock,true) | 41 => (.goldBlock,true) | 57 => (.diamondBlock,true)
    | 56 => (.diamondOre,true) | 14 => (.goldOre,true)
    | 73 | 74 => (.redstoneOre,true)
    | 15 => (.ironOre,true) | 16 => (.coalOre,true) | 58 => (.workbench,true) | 61 => (.furnace,true) | 62 => (.furnace,false)
    | 23 => (.dispenser,true) | 54 => (.chest,true) | 130 | 146 => (.chest,false)
    | 48 => (.mossyCobble,true)
    | 88 => (.soulSand,true) | 89 => (.glowstone,true)
    | 13 => (.gravel,true) | 49 => (.obsidian,true) | 87 => (.netherrack,true)
    | 51 => (.fire,true)
    | 6 | 30 | 31 | 32 | 37 | 38 | 39 | 40 | 50 | 78 => (.air,false)
    | 12 => (.sand,true) | 24 => (.sandstone,true) | 79 => (.ice,true) | 20 => (.glass,true) | 45 => (.bricks,true) | 21 => (.lapisOre,true) | 82 => (.clay,true) | 35 => (.wool,true)
    | 110 => (.dirt,false) | 161 => (.leaves,false) | 162 => (.wood,false)
    | _ => (.stone,false)
  ⟨block, if exact && variant == 0 then none else some s!"legacy:{id}:{variant}",none⟩

private def need (v : Option α) (msg : String) : Except String α :=
  match v with | some x => .ok x | none => .error msg

private def required (t : Nbt.Tag) (name : String) : Except String Nbt.Tag :=
  need (t.field name) s!"Missing NBT field {name}"

private def asInt (t : Nbt.Tag) (name : String) : Except String Int := do
  need (← required t name).int? s!"Invalid integer {name}"

private def bytes (t : Nbt.Tag) (name : String) (size : Nat) : Except String ByteArray := do
  let .bytes b ← required t name | throw s!"Invalid {name} byte array"
  if b.size != size then throw s!"Invalid {name} size {b.size}, expected {size}"
  return b

private def optionalBytes (t : Nbt.Tag) (name : String) (size : Nat) : Except String ByteArray :=
  if (t.field name).isNone then pure .empty else bytes t name size

private inductive Cells where
  | numeric (ids variant add : ByteArray) (beta : Bool)
  | paletted (names : Array Material) (bits : Nat) (words : Array UInt64) (padded : Bool)

private def readSection (sec : Nbt.Tag) (dataVersion : Int) : Except String (Option Cells) := do
  if (sec.field "Blocks").isSome then
    return some (.numeric (← bytes sec "Blocks" 4096) (← optionalBytes sec "Data" 2048)
      (← optionalBytes sec "Add" 2048) false)
  let modern := sec.field "block_states"
  let t := modern.getD sec
  let paletteKey := if modern.isSome then "palette" else "Palette"
  let dataKey := if modern.isSome then "data" else "BlockStates"
  if (t.field paletteKey).isNone then
    if modern.isSome || (t.field dataKey).isSome then throw "Missing sec block palette"
    return none
  let some pal := (← required t paletteKey).array? | throw "Malformed block palette"
  if pal.isEmpty || pal.size > 4096 then throw "Invalid palette length"
  let names ← pal.mapM fun item => do
    let some name := (← required item "Name").str? | throw "Missing palette name"
    if name.isEmpty then throw "Empty palette name"
    let state := item.field "Properties"
    if name == "minecraft:detector_rail" || name == "detector_rail" then
      let prop := fun (k : String) => state.bind fun t => (t.field k).bind Nbt.Tag.str?
      let shape : Rails.Shape ← match (prop "shape").getD "north_south" with
        | "north_south" => pure 0 | "east_west" => pure 1
        | "ascending_east" => pure 2 | "ascending_west" => pure 3
        | "ascending_north" => pure 4 | "ascending_south" => pure 5
        | _ => throw "Invalid detector rail shape"
      let on ← match (prop "powered").getD "false" with
        | "true" => pure true | "false" => pure false | _ => throw "Invalid detector rail power"
      return ⟨.air,if prop "waterlogged" == some "true" then some "waterlogged detector rail" else none,some (.rail .detector shape on)⟩
    else if name == "minecraft:snow" || name == "snow" then
      match state with
      | none => return ⟨.snowLayer 0, none,none⟩
      | some (.compound fields) =>
        let some n := (fields.toList.lookup "layers").bind (fun t => t.str?.bind String.toNat?) | throw "Missing Minecraft snow layers"
        if h : 0 < n ∧ n ≤ 8 then
          return ⟨.snowLayer ⟨n-1,by omega⟩, if fields.size > 1 then some "extra snow properties" else none,none⟩
        else throw "Minecraft snow layer count must be 1–8"
      | _ => throw "Invalid Minecraft snow properties"
    else
    if name == "minecraft:water" || name == "water" then paletteFluid state else
    if name == "minecraft:lava" || name == "lava" then paletteFluid state true else
      return named name state.isSome
  let bits := max 4 (Nat.log2 (pal.size-1) + 1)
  let padded := modern.isSome || dataVersion ≥ 2529
  let expected := if padded then (4096 + 64/bits - 1)/(64/bits) else (4096*bits+63)/64
  match t.field dataKey with
  | none =>
    if pal.size != 1 then throw "Missing packed block data"
    return some (.paletted names bits #[] padded)
  | some (.longs words) =>
    if words.size != expected then throw s!"Invalid {dataKey} length {words.size}, expected {expected}"
    return some (.paletted names bits words padded)
  | _ => throw "Malformed packed block array"

private def nibble (data : ByteArray) (i : Nat) : Nat :=
  if data.isEmpty then 0 else ((data[i/2]!.toNat >>> (4*(i%2))) &&& 15)

private def Cells.atCell (cells : Cells) (x y z localY : Nat) : Except String Material := do
  let i := localY*256 + z*16 + x
  match cells with
  | .numeric ids variant add beta =>
    let i := if beta then (x*16+z)*128+y else i
    return legacyMaterial (ids[i]!.toNat + 256*nibble add i) (nibble variant i)
  | .paletted names bits words padded =>
    if words.isEmpty then return names[0]!
    let per := 64/bits
    let word := if padded then i/per else i*bits/64
    let shift := if padded then i%per*bits else i*bits%64
    let mut v := words[word]!.toNat >>> shift
    if !padded && shift+bits > 64 then v := v ||| (words[word+1]!.toNat <<< (64-shift))
    let id := v &&& ((1 <<< bits)-1)
    need names[id]? s!"Block palette index out of bounds: {id}"

private structure Column where
  beta : Option Cells := none
  sections : Std.HashMap Int Cells := ∅
  minSection : Int := 0
  maxSection : Int := 15

private def decodeColumn (root : Nbt.Tag) (cx cz : Int) : Except String Column := do
  let t := (root.field "Level").getD root
  if (← asInt t "xPos") != cx || (← asInt t "zPos") != cz then
    throw "Chunk coordinates disagree with the region directory"
  if (t.field "Blocks").isSome then
    return {beta := some (.numeric (← bytes t "Blocks" 32768) (← optionalBytes t "Data" 16384) .empty true),
            maxSection := 7}
  let modern := t.field "sections"
  let some raw := modern <|> t.field "Sections" | throw "Unrecognized chunk layout"
  let some entries := raw.array? | throw "Invalid sec list"
  let version := ((root.field "DataVersion").bind Nbt.Tag.int?).getD 0
  let mut col : Column := {minSection := if modern.isSome then -4 else 0,
                            maxSection := if modern.isSome then 19 else 15}
  let mut seen : Std.HashSet Int := ∅
  for sec in entries do
    let y ← asInt sec "Y"
    let some cells ← readSection sec version | continue
    if y < -8 || y > 31 then throw s!"Unsupported terrain sec Y {y} (supported -8..31)"
    if seen.contains y then throw "Duplicate terrain sec"
    seen := seen.insert y
    col := {col with minSection := min y col.minSection, maxSection := max y col.maxSection,
                     sections := col.sections.insert y cells}
  return col

private structure Bounds where
  cx : Int
  cz : Int
  bottom : Int
  top : Int

private structure Build where
  world : World := World.empty
  columns : Array Bounds := #[]
  tally : Std.HashMap String Nat := ∅
  chests : Chests.Table := #[]
  furnaces : Furnaces.Table := #[]
  rails : Rails.Layout := {}
  carts : Array Rails.Cart := #[]
  circuitParts : Redstone.Layout := #[]

private def appendColumn (acc : Build) (root : Nbt.Tag) (cx cz : Int) : Except String Build := do
  let col ← decodeColumn root cx cz
  let mut world := acc.world
  let mut tally := acc.tally
  let mut rails := acc.rails
  let mut circuitParts := acc.circuitParts
  for j in [:(col.maxSection-col.minSection+1).toNat] do
    let sy := col.minSection+j
    let cells := col.beta <|> col.sections[sy]?
    if cells.isNone && sy ≥ 1 then continue
    let mut chunk : Chunk := ∅
    for y in [:16] do
      let wy := sy*16+y
      for z in [:16] do
        for x in [:16] do
          let p : Pos := ⟨cx*16+x,wy,cz*16+z⟩
          let m ← match cells with
            | none => pure (⟨.air, none, none⟩ : Material)
            | some c => c.atCell x wy.toNat z y
          if let some (.floorLever on) := m.fixture then
            circuitParts := circuitParts.push ({p with y := p.y-1},.lever on)
          if let some (.rail kind shape on) := m.fixture then
            let k := Rails.key p
            rails := (rails.put p (Rails.shapePorts shape).1 (kind == .powered)).setShape p shape
            if kind == .detector then
              rails := {rails with detectors := rails.detectors.insert k}
              if on then rails := {rails with detectorOn := rails.detectorOn.insert k}
            else if kind == .powered then
              rails := {rails with powerBytes := rails.powerBytes.insert k}
              if on then rails := {rails with charged := rails.charged.insert k}
          if let some key := m.note then tally := tally.insert key ((tally[key]?.getD 0)+1)
          if m.block != terrain p then chunk := chunk.insert p.offset m.block
    if !chunk.isEmpty then world := {world with chunks := world.chunks.insert (cx,sy,cz) chunk}
  let (chests,withItems) ← ChestImport.read world root cx cz acc.chests tally
  let (furnaces,notes) ← ChestImport.readFurnaces world root cx cz acc.furnaces withItems
  let (carts,notes) ← CartImport.read root rails cx cz acc.carts notes
  return {world, tally := notes, chests, furnaces, rails, carts, circuitParts, columns := acc.columns.push ⟨cx,cz,col.minSection*16,(col.maxSection+1)*16⟩}

private def be (a : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for k in [:n] do v := v*256+a[i+k]!.toNat
  return v

private def readExact (h : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  let b ← h.read n.toUSize
  if b.size != n then throw (IO.userError "Unexpected end of Minecraft file")
  return b

private def readLimited (p : FilePath) : IO ByteArray := do
  let m ← p.metadata
  if m.type != .file || m.byteSize > 16*1024*1024 then throw (IO.userError "Expected a file up to 16 MiB")
  IO.FS.withFile p .read fun h => readExact h m.byteSize.toNat

private def skipBytes (h : IO.FS.Handle) (n : Nat) : IO Unit := do
  for i in [:(n+65535)/65536] do
    let _ ← readExact h (min 65536 (n-i*65536))

private structure Location where
  start : Nat
  sectors : Nat
  cx : Int
  cz : Int

private def scanRegion (p : FilePath) (rx rz x0 x1 z0 z1 : Int) (initial : Build) : IO Build := do
  let stat ← p.metadata
  if stat.type != .file || stat.byteSize > 512*1024*1024 || stat.byteSize < 8192 then
    throw (IO.userError "Expected a region file between 8 KiB and 512 MiB")
  IO.FS.withFile p .read fun h => do
    let header ← readExact h 8192
    let mut wanted : Array Location := #[]
    for dz in [:(z1-z0+1).toNat] do
      for dx in [:(x1-x0+1).toNat] do
        let cx := x0+dx; let cz := z0+dz
        if cx/32 != rx || cz/32 != rz then continue
        let atByte := 4*((cz%32).toNat*32+(cx%32).toNat)
        let sector := be header atByte 3
        let count := be header (atByte+3) 1
        if sector == 0 && count == 0 then continue
        if sector < 2 || count == 0 || (sector+count)*4096 > stat.byteSize.toNat then
          throw (IO.userError "Invalid region sector allocation")
        wanted := wanted.push ⟨sector*4096,count,cx,cz⟩
    let mut pos := 8192
    let mut acc := initial
    for entry in wanted.qsort (fun a b => a.start < b.start) do
      if entry.start < pos then throw (IO.userError "Overlapping region chunk entries")
      skipBytes h (entry.start-pos)
      let info ← readExact h 5
      let size := be info 0 4
      let flag := info[4]!.toNat
      if size == 0 || size+4 > entry.sectors*4096 then throw (IO.userError "Invalid compressed chunk length")
      let payload ← if flag >= 128 then do
        if size != 1 then throw (IO.userError "Invalid external chunk header")
        readLimited (p.parent.getD "." / s!"c.{entry.cx}.{entry.cz}.mcc")
      else readExact h (size-1)
      let used := if flag >= 128 then 5 else size+4
      skipBytes h (entry.sectors*4096-used)
      pos := entry.start+entry.sectors*4096
      let raw ← match flag%128 with
        | 1 | 2 => Nbt.inflate payload
        | 3 => pure payload
        | c => throw (IO.userError s!"Unsupported region compression {c}")
      let root ← IO.ofExcept (Nbt.parse raw)
      acc ← IO.ofExcept (appendColumn acc root entry.cx entry.cz)
    return acc

private def directRegion (p : FilePath) : Option (Int × Int) := do
  let name ← p.fileName
  let ["r",x,z,ext] := name.splitOn "." | none
  if ext != "mcr" && ext != "mca" then none else return (← x.toInt?, ← z.toInt?)

private def worldRoot (source : FilePath) : FilePath :=
  let dir := if (directRegion source).isSome then source.parent.getD "." else source
  if dir.fileName == some "region" then dir.parent.getD "." else dir

def spawnXZ (source : FilePath) : IO (Int × Int) := do
  let level := worldRoot source / "level.dat"
  let saved ← if ← level.pathExists then do
    let root ← IO.ofExcept <| Nbt.parse (← Nbt.inflate (← readLimited level))
    let d ← IO.ofExcept <| required root "Data"
    pure (some (← IO.ofExcept (asInt d "SpawnX"), ← IO.ofExcept (asInt d "SpawnZ")))
  else pure none
  if let some (rx,rz) := directRegion source then
    let header ← IO.FS.withFile source .read fun h => readExact h 8192
    if let some (x,z) := saved then
      let i := 4*((z/16%32).toNat*32+(x/16%32).toNat)
      if x/512 == rx && z/512 == rz && be header i 3 != 0 then return (x,z)
    let mut best : Option (Nat × Int × Int) := none
    for i in [:1024] do
      if be header (4*i) 3 == 0 then continue
      let x : Int := i%32; let z : Int := i/32
      let distance := (x-16).natAbs + (z-16).natAbs
      if best.isNone || distance < (best.map Prod.fst).getD 0 then
        best := some (distance, rx*512 + x*16+8, rz*512 + z*16+8)
    if let some (_,x,z) := best then return (x,z)
    throw (IO.userError "Region contains no allocated chunks")
  if let some p := saved then return p
  throw (IO.userError "Missing level.dat; specify the centre X and Z explicitly")

private def findSpawn (acc : Build) (x z : Int) : Option Pos := Id.run do
  let sites := acc.columns.qsort fun a b =>
    (a.cx*16+8-x).natAbs+(a.cz*16+8-z).natAbs < (b.cx*16+8-x).natAbs+(b.cz*16+8-z).natAbs
  for chunk in sites do
    for i in [:256] do
      let wx := chunk.cx*16 + ((x%16+i%16)%16)
      let wz := chunk.cz*16 + ((z%16+i/16)%16)
      for n in [:(chunk.top-chunk.bottom).toNat] do
        let p : Pos := ⟨wx,chunk.top-n,wz⟩
        if canStand acc.world p then return some p
  return none

def importArea (source : FilePath) (centerX centerZ : Int) (radius : Nat := 0) : IO Imported := do
  if radius > 2 then throw (IO.userError "Maximum Minecraft import radius is 2 chunks")
  let cx := centerX/16; let cz := centerZ/16
  let x0 := cx-radius; let x1 := cx+radius
  let z0 := cz-radius; let z1 := cz+radius
  let mut acc : Build := {}
  if let some (rx,rz) := directRegion source then
    acc ← scanRegion source rx rz x0 x1 z0 z1 acc
  else
    let dir := if source.fileName == some "region" then source else source / "region"
    unless ← dir.isDir do throw (IO.userError s!"Missing region directory {dir}")
    for dz in [:(z1/32-z0/32+1).toNat] do
      for dx in [:(x1/32-x0/32+1).toNat] do
        let rx := x0/32+dx; let rz := z0/32+dz
        let base := s!"r.{rx}.{rz}"
        let mca := dir / (base++".mca")
        let mcr := dir / (base++".mcr")
        if ← mca.pathExists then acc ← scanRegion mca rx rz x0 x1 z0 z1 acc
        else if ← mcr.pathExists then acc ← scanRegion mcr rx rz x0 x1 z0 z1 acc
  if acc.columns.isEmpty then throw (IO.userError "No populated Minecraft chunks in the selected area")
  let some spawn := findSpawn acc centerX centerZ | throw (IO.userError "No safe spawn in imported terrain")
  let level := worldRoot source / "level.dat"
  let (armour,tally) ← if ← level.pathExists then do
    let root ← IO.ofExcept <| Nbt.parse (← Nbt.inflate (← readLimited level))
    let data ← IO.ofExcept <| required root "Data"
    if let some player := data.field "Player" then
      IO.ofExcept <| ChestImport.playerArmour player ((data.field "DataVersion").bind Nbt.Tag.int? |>.getD 0) acc.tally
    else pure (Armour.blank,acc.tally)
  else pure (Armour.blank,acc.tally)
  return {world := acc.world, spawn,armour, chunks := acc.columns.size, missing := (2*radius+1)^2-acc.columns.size,
          chests := acc.chests, furnaces := acc.furnaces, rails := acc.rails, carts := acc.carts, circuitParts := acc.circuitParts, substitutions := tally.toArray.qsort (fun a b => a.1 < b.1)}

end Voxel.Minecraft
