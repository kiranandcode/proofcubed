import Voxel.DungeonWorld
import Voxel.WorldSeed
import Lean.Data.Json.Parser
import Voxel.TerrainCodec
import Voxel.ToolMigration
import Voxel.Workbench
import Voxel.TorchItems
import Voxel.CircuitItems

namespace Voxel
open Lean

def withWorldLock (path : System.FilePath) (work : IO α) : IO α := do
  if let some parent := path.parent then IO.FS.createDirAll parent
  let lock ← IO.FS.Handle.mk (path.addExtension "lock") .append
  unless ← lock.tryLock do
    throw (IO.userError "World is already open")
  try work finally lock.unlock

private def validateContainers (generator : Generator) (chests : Chests.Table) (furnaces : Furnaces.Table)
    (edits : Array (Pos × Block)) : Except String Unit := do
  if chests.isEmpty && furnaces.isEmpty then return
  let key := fun (p : Pos) => (p.x,p.y,p.z)
  let mut expected : Std.HashMap (Int × Int × Int) Block := ∅
  for (p,cells) in chests do
    if (cells.size != Chests.size && cells.size != Chests.dispenserBlank.size) || !cells.all Slots.valid then throw "Invalid saved storage inventory"
    if expected.contains (key p) then throw "Duplicate saved storage position"
    expected := expected.insert (key p) (if cells.size == Chests.dispenserBlank.size then .dispenser else .chest)
  for (p,f) in furnaces do
    if !Furnaces.valid f then throw "Invalid furnace inventory or timer"
    if expected.contains (key p) then throw "Duplicate saved container position"
    expected := expected.insert (key p) .furnace
  let mut observed : Std.HashMap (Int × Int × Int) Block := ∅
  for (p,b) in edits do
    if expected.contains (key p) then observed := observed.insert (key p) b
  for ((x,y,z),b) in expected do
    if observed.getD (x,y,z) ((World.generated generator).baseTerrain ⟨x,y,z⟩) != b then throw "Saved container has no matching block"

private def decodeLayer (json : Json) : Except String Save :=
  let fresh : Session := {}
  let defaults := Json.mkObj [("betaLiquidQueue",Json.null),("hellLight",Json.arr #[]),("hellLoaded",Json.null),("betaHellEnabled",toJson false),("hurtCamera",Json.null),("betaStill",Json.null),("protectedTreeColumns",Json.null),("leafDecay",Json.null),("saplingSpecies",Json.null),("protectedBetaColumns",Json.null),("dungeonChunks",Json.null),("portals",Json.arr #[]), ("otherDimension",Json.null), ("portalTicks",toJson (0 : Nat)), ("portalLocked",toJson false),("generator",toJson Generator.legacy),("armour",toJson fresh.armour),("armourCarry",toJson fresh.armourCarry),("benchPos",Json.null),("torches",Json.arr #[]),("boats",toJson fresh.boats),("ridingBoat",Json.null),("earned",toJson fresh.earned),("defeatedWalkers",toJson fresh.defeatedWalkers),("oreVeinsReady",toJson false),("yaw", toJson fresh.yaw), ("pitch", toJson fresh.pitch),
                              ("firstPerson", toJson true), ("body", toJson fresh.body),
                              ("ranged",toJson fresh.ranged), ("deathPoses", Json.arr #[]), ("drops", toJson fresh.drops), ("spider",Json.null),("cages",Json.arr #[]),("residents",Json.arr #[]),("residentSerial",toJson (0 : Nat)), ("cows",toJson fresh.cows), ("sheep",toJson fresh.sheep), ("pigs",toJson fresh.pigs), ("creatures", toJson fresh.creatures), ("worldTime", toJson fresh.worldTime), ("health", toJson fresh.health), ("deaths", toJson fresh.deaths),
                              ("apples", toJson fresh.apples), ("pickWear", toJson fresh.pickWear), ("stoneWear", toJson fresh.stoneWear),
                              ("airTicks", toJson fresh.airTicks), ("drownTicks", toJson fresh.drownTicks),
                              ("rails", toJson fresh.rails),("carts",toJson fresh.carts),("ridingCart",Json.null),("circuitParts", Json.arr #[]), ("crops", Json.arr #[]), ("saplings", Json.arr #[]), ("farmland", Json.arr #[]), ("clearedGrass", Json.arr #[]), ("farmTime", toJson (0 : Nat)), ("durabilityVersion", toJson (0 : Nat)), ("waterRouting", toJson (0 : Nat)), ("randomTickSeed",toJson fresh.randomTickSeed.toNat),("randomTickWarm",toJson false),("waterActive",Json.null),("lavaPending", Json.null), ("waterPending", Json.null), ("waterDelays", Json.null), ("furnaces", toJson fresh.furnaces), ("chests", toJson fresh.chests), ("crafting", toJson fresh.crafting), ("spawnPoint", toJson fresh.spawnPoint)]
  do
    let fields ← json.getObj?
    let version ← (← json.getObjVal? "version").getNat?
    let (metadata, edits) ← match version, fields.get? "terrainRuns" with
      | 1, none => pure (json, none)
      | 2, some packed => do
        if fields.contains "edits" then throw "Save contains two terrain encodings"
        let edits ← TerrainCodec.decode packed
        let fields := ((fields.erase "terrainRuns").insert "edits" (.arr #[])).insert "version" (toJson 1)
        pure (Json.obj fields, some edits)
      | 1, some _ => throw "Version 1 save cannot contain terrain runs"
      | 2, none => throw "Version 2 save has no terrain runs"
      | _, _ => throw "Unsupported world version"
    let metadata := match metadata.getObjVal? "otherDimension" with
      | .ok (.obj layer) => metadata.mergeObj (Json.mkObj [
          ("otherDimension", (Json.mkObj [("saplingSpecies",Json.null),("leafDecay",Json.null),("ranged",toJson fresh.ranged),("spider",Json.null),("cages",Json.arr #[]),("residents",Json.arr #[]),("residentSerial",toJson (0 : Nat)),("randomTickSeed",toJson fresh.randomTickSeed.toNat),("randomTickWarm",toJson false),("waterActive",Json.null),("lavaPending",Json.null)]).mergeObj (.obj layer))])
      | _ => metadata
    let saved : Save ← fromJson? (defaults.mergeObj metadata)
    if saved.betaLiquidQueue.any (fun q => !q.valid) then throw "Invalid scheduled liquids"
    if saved.betaDecorationRng.any (· ≥ 2^48) then throw "Invalid decoration state"
    let ids : Std.HashSet Nat := saved.residents.foldl (fun seen r => seen.insert r.id) ∅
    let positions : Std.HashSet (Int × Int × Int) := saved.cages.foldl (fun seen c => seen.insert (c.pos.x,c.pos.y,c.pos.z)) ∅
    if !saved.residents.all (fun r => r.mob.valid && r.id < saved.residentSerial) ||
        ids.size != saved.residents.size then throw "Invalid dungeon occupant"
    if saved.cages.any (fun c => c.delay < -1 || c.delay ≥ 800 || c.rng ≥ 2^48) then throw "Invalid spawner clock"
    if positions.size != saved.cages.size then throw "Duplicate spawner clock"
    if !Armour.valid saved.armour || saved.armourCarry ≥ 25 then throw "Invalid saved armour"
    let saved ← ToolMigration.upgradeWear saved
    let saved := if ((metadata.getObjVal? "inventory").bind (·.getObjVal? "diamondOre")).isOk then saved
      else ToolMigration.migrate saved ToolMigration.expandedTool
    let saved := {saved with edits := edits.getD saved.edits,
                             oreVeinsReady := saved.oreVeinsReady && fields.contains "circuitParts" && ((metadata.getObjVal? "inventory").bind (·.getObjVal? "goldOre")).isOk}

    let cages := if fields.contains "cages" then saved.cages else DungeonActors.restoreCages #[] saved.edits saved.generator
    let saved := {saved with cages}
    if saved.lavaPending.any (fun schedule => !schedule.valid) then throw "Invalid lava schedule"
    if let some waits := saved.waterDelays then
      let some pending := saved.waterPending | throw "Water deadlines without pending cells"
      if waits.size != pending.size then throw "Missing water deadline"
      let mut previous := 0
      for delay in waits do
        if delay < previous || delay > Flow.waterDelay then throw "Invalid water deadline"
        previous := delay
    if (Redstone.index saved.circuitParts).size != saved.circuitParts.size then
      throw "Duplicate circuit position"
    if !saved.boats.all Boats.valid || saved.ridingBoat.any (· ≥ saved.boats.size) then throw "Invalid saved boat"
    if let some idx := saved.ridingBoat then
      let some b := saved.boats[idx]? | throw "Missing occupied boat"
      let some rider := saved.body | throw "Missing boat rider"
      if saved.health == 0 || rider.x != b.x || rider.y != (Boats.seat b).y || rider.z != b.z then
        throw "Invalid boat rider position"
    if saved.ranged.skeleton.any (fun k => k.health == 0 || k.health > 20) ||
        !saved.ranged.arrows.all (fun a => a.groundTicks < 1200 && a.velocity.x.natAbs ≤ 4500 &&
          a.velocity.y.natAbs ≤ 4500 && a.velocity.z.natAbs ≤ 4500) then throw "Invalid ranged actor or arrow"
    if saved.spider.any (fun m => !Spider.valid m) then throw "Invalid saved spider"
    if saved.hurtCamera.any (·.remaining > 25) then throw "Invalid hurt-camera time"
    if saved.cows.animal.any (fun c => c.health == 0 || c.hurt > 25 || c.impact.any (·.ticks > 20) || c.flee > 100 || c.stride ≥ 48) then
      throw "Invalid saved cow"
    if saved.sheep.animal.any (fun c => c.health == 0 || c.hurt > 25 || c.impact.any (·.ticks > 20) || c.flee > 100 || c.stride ≥ 48 || c.yieldCount.val > 1) then
      throw "Invalid saved sheep"
    if saved.pigs.pig.any (fun p => p.health.val == 0 || p.hurt > 25 || p.impact.any (·.ticks > 20) || p.flee > 100 || p.stride ≥ 48) then
      throw "Invalid saved pig"
    if saved.carts.any (fun c => c.phase > 1000 || c.speed.natAbs > 160) ||
        saved.ridingCart.any (fun i => i ≥ saved.carts.size) then throw "Invalid saved minecart"
    if saved.ridingBoat.isSome && saved.ridingCart.isSome then throw "Player occupies two vehicles"
    if let some idx := saved.ridingCart then
      let some cart := saved.carts[idx]? | throw "Missing occupied cart"
      if !cart.rideable then throw "This minecart has no rider seat"
      let seat := cart.seat saved.rails
      let some rider := saved.body | throw "Missing minecart rider"
      if saved.health == 0 || rider.x != seat.x || rider.y != seat.y || rider.z != seat.z then
        throw "Invalid minecart rider position"
    let mut fixtures : Std.HashSet (Int × Int × Int) := ∅
    for t in saved.torches do
      let k := (t.cell.x,t.cell.y,t.cell.z)
      if fixtures.contains k then throw "Duplicate torch position"
      if saved.rails.has t.cell then throw "Overlapping torch and rail"
      fixtures := fixtures.insert k
    for points in [saved.farmland.map Prod.fst,saved.clearedGrass] do
      let mut seen : Std.HashSet (Int × Int × Int) := ∅
      for p in points do
        let key := (p.x,p.y,p.z)
        if seen.contains key then throw "Duplicate saved farm position"
        seen := seen.insert key
    let mut rooted : Std.HashSet (Int × Int × Int) := ∅
    for (p,_) in saved.crops do
      if rooted.contains (p.x,p.y,p.z) then throw "Duplicate crop position"
      rooted := rooted.insert (p.x,p.y,p.z)
    let circuit := Redstone.index saved.circuitParts
    for (p,_) in saved.crops do
      if fixtures.contains (p.x,p.y+1,p.z) || circuit.contains (Redstone.key p) || saved.rails.has {p with y := p.y+1} then throw "Overlapping crop"
    for (p,_) in saved.saplings do
      let k := (p.x,p.y,p.z)
      if rooted.contains k || fixtures.contains (p.x,p.y+1,p.z) || circuit.contains k || saved.rails.has {p with y := p.y+1} then
        throw "Overlapping sapling"
      rooted := rooted.insert k
    for (p,_) in saved.circuitParts do
      if fixtures.contains (p.x,p.y+1,p.z) || saved.rails.has {p with y := p.y+1} then throw "Overlapping circuit"
    validateContainers saved.generator saved.chests saved.furnaces saved.edits
    if saved.crafting.cells.size != 9 || saved.crafting.cursor ≥ 9 then
      throw "Invalid saved crafting grid"
    for d in saved.drops do
      if d.count == 0 || !Slots.valid {name := d.name, count := 1, wear := d.wear} then
        throw "Invalid dropped stack"
    let w := saved.crafting
    let physical := !w.slots.isEmpty
    if physical then
      if w.slots.size != Slots.size || w.hotbar ≥ Slots.hotbarSize || w.ingredient ≥ Slots.size then
        throw "Invalid saved backpack dimensions or selection"
      if !w.slots.all Slots.valid || !w.cells.all Slots.valid || !Slots.valid w.held then
        throw "Invalid saved item count or wear"
      for v in w.overflow do
        if v.count == 0 || !Slots.valid {v with count := 1} || (v.wear > 0 && v.count != 1) then
          throw "Invalid migration reserve"
    else
      if w.held != {} || !w.overflow.isEmpty || w.hotbar != 0 then throw "Incomplete saved backpack"
      for cell in w.cells do
        if cell.name.isEmpty != (cell.count == 0) || cell.wear != 0 then throw "Invalid legacy crafting stack"
    let mut names : Std.HashSet String := if physical then {"default:apple"} else ∅
    let oldInventory ← metadata.getObjVal? "inventory"
    for b in materials do
      let field := match b with
        | .spruceWood => "spruceWood" | .birchWood => "birchWood"
        | .spruceLeaves => "spruceLeaves" | .birchLeaves => "birchLeaves"
        | .mossyCobble => "mossyCobble"
        | .glowstone => "glowstone" | .soulSand => "soulSand"
        | .sand => "sand" | .sandstone => "sandstone" | .glass => "glass" | .bricks => "bricks" | .clay => "clay" | .wool => "wool" | .ice => "ice" | .lapisOre => "lapisOre"
        | .obsidian => "obsidian" | .netherrack => "netherrack" | .gravel => "gravel"
        | .ironBlock => "ironBlock" | .goldBlock => "goldBlock" | .diamondBlock => "diamondBlock"
        | .dispenser => "dispenser" | .chest => "chest" | .ironOre => "ironOre" | .coalOre => "coalOre" | .furnace => "furnace" | .redstoneOre => "redstoneOre" | .cobble => "cobble" | .diamondOre => "diamondOre" | .goldOre => "goldOre" | .workbench => "workbench"
        | _ => ""
      if field.isEmpty || (oldInventory.getObjVal? field).isOk then names := names.insert (nodeName b)
    for stack in w.extra do
      if stack.name.isEmpty || stack.count == 0 || stack.wear != 0 || names.contains stack.name then
        throw "Invalid or duplicate saved inventory stack"
      names := names.insert stack.name

    if physical then
      let snapshot : Session := {crafting := w, game := {Game.initial with inventory := saved.inventory}, slot := saved.slot}
      let projected := Workbench.syncSlots snapshot
      return {saved with inventory := projected.game.inventory, crafting := projected.crafting,
                         apples := projected.apples, pickWear := projected.pickWear, stoneWear := projected.stoneWear}
    return saved

def decodeSave (json : Json) : Except String Save := do
  let saved ← decodeLayer json
  if saved.portalTicks ≥ portalChargeSteps then throw "Invalid portal timer"
  if let some l := saved.otherDimension then
    let paired := match saved.generator, l.generator with
      | .nether 0, .legacy | .legacy, .nether 0 | .netherDeposits 0, .legacy | .legacy, .netherDeposits 0 => true
      | .nether n, .overworld k | .overworld k, .nether n
      | .netherDeposits n, .overworld k | .overworld k, .netherDeposits n
        => n == k
      | _,_ => false
    unless paired do throw "Invalid dimension pair"
    let inactive : Save := {saved with
      version := 1, betaStill := l.betaStill, otherDimension := none, generator := l.generator, edits := l.edits
      portals := l.portals, torches := l.torches, circuitParts := l.circuitParts, rails := l.rails
      carts := l.carts, boats := l.boats, ridingCart := none, ridingBoat := none, cages := l.cages, residents := l.residents, residentSerial := l.residentSerial, spider := l.spider, cows := l.cows, sheep := l.sheep.getD {}
      ranged := l.ranged, pigs := l.pigs, creatures := l.creatures, deathPoses := l.deathPoses, drops := l.drops
      chests := l.chests, furnaces := l.furnaces, crops := l.crops, saplings := l.saplings
      leafDecay := l.leafDecay, saplingSpecies := l.saplingSpecies
      farmland := l.farmland, clearedGrass := l.clearedGrass, waterPending := l.waterPending
      waterDelays := l.waterDelays, waterActive := l.waterActive, randomTickWarm := l.randomTickWarm, randomTickSeed := l.randomTickSeed, lavaPending := l.lavaPending}
    discard <| decodeLayer (toJson inactive)
  return saved

def newSession (seed : Nat) : Session :=
  let generator := Generator.overworld seed
  let home := World.spawnFor generator
  let world := ((World.generated generator).withSpawnPond).withOreVeins home true
  Workbench.syncSlots {
    player := home, spawnPoint := home, body := some (Physics.spawn home)
    oreVeinsReady := true, dungeonChunks := some (DungeonVisits.restore #[]), game := {world}}

def loadSession (path : System.FilePath) (seed : Option Nat := none) : IO Session := do
  if !(← path.pathExists) then
    let id ← match seed with | some n => pure n | none => IO.rand 0 (2^63-1)
    return newSession id
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let saved : Save ← IO.ofExcept (decodeSave json)
  let restored ← IO.ofExcept saved.restore
  let inventory ← IO.ofExcept (json.getObjVal? "inventory")
  let world := if (json.getObjVal? "spawnPoint").isOk && !(inventory.getObjVal? "diamondOre").isOk then
    restored.game.world.withFrontierDiamonds saved.spawnPoint else restored.game.world
  return Workbench.syncSlots (TorchItems.sweep (CircuitItems.sweep {restored with game := {restored.game with world}}))

private structure TerrainCache where
  world : World
  json : String

initialize terrainCache : IO.Ref (Option TerrainCache) ← IO.mkRef none

private local instance : ReflBEq Chunk := ⟨fun {c} => (Std.HashMap.Equiv.refl c).beq⟩

private def sameWorld (a b : World) : Bool :=
  withPtrEq a b (fun _ => a.chunks == b.chunks) (by
    intro eq
    subst b
    exact (Std.HashMap.Equiv.refl a.chunks).beq)

private def terrainText (w : World) : IO String := do
  if let some cached ← terrainCache.get then
    if sameWorld w cached.world then return cached.json
  let encoded := (← IO.ofExcept (TerrainCodec.encode w)).compress
  terrainCache.set (some ⟨w,encoded⟩)
  return encoded

def persistSession (s : Session) (path : System.FilePath) : IO Unit := do
  if let some parent := path.parent then IO.FS.createDirAll parent

  let s := Workbench.syncSlots s
  let metadata := {s with game := {s.game with world := {s.game.world with chunks := ∅}}}
  let fields ← IO.ofExcept (toJson metadata.save).getObj?
  let header := (Json.obj ((fields.erase "edits").insert "version" (toJson 2))).compress
  let terrain ← terrainText s.game.world
  let tmp := path.addExtension "tmp"
  IO.FS.withFile tmp .write fun out => do
    out.putStr (header.dropEnd 1).toString
    out.putStr ",\"terrainRuns\":"
    out.putStr terrain
    out.putStr "}"
  IO.FS.rename tmp path

end Voxel
