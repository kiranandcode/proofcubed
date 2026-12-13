import Voxel.BetaLiquidQueue
import Voxel.HellLight
import Voxel.DungeonVisits
import Voxel.DungeonActors
import Voxel.Spider
import Voxel.FishHook
import Voxel.Milestones
import Voxel.Torches
import Voxel.DetectorRail
import Voxel.Redstone
import Voxel.Boats
import Voxel.Analysis
import Voxel.Breath
import Voxel.LavaSchedule
import Voxel.Effects
import Voxel.DeathPose
import Voxel.Creatures
import Voxel.Pigs
import Voxel.Drops
import Voxel.Crafting
import Voxel.ArmourGear
import Voxel.ChestSpill
import Voxel.Arbor
import Lean.Data.Json.FromToJson.Basic

namespace Voxel
open Lean

private local instance : ToJson UInt32 := ⟨fun seed => toJson seed.toNat⟩
private local instance : FromJson UInt32 where
  fromJson? j := do
    let n ← j.getNat?
    if n < 2^32 then return n.toUInt32 else throw "Invalid random tick seed"

private local instance : ToJson (Fin 8) := ⟨fun level => toJson level.val⟩
private local instance : FromJson (Fin 8) where
  fromJson? j := do
    let n ← j.getNat?
    if h : n < 8 then return ⟨n,h⟩ else throw "Water flow level must be 0–7"

deriving instance ToJson, FromJson for Flora
private local instance : ToJson (Std.HashMap (Fin 8) Nat) := ⟨fun m => toJson m.toArray⟩
private local instance : ToJson (Std.HashMap Flora Nat) := ⟨fun m => toJson m.toArray⟩
deriving instance ToJson, FromJson for BetaLiquidQueue.Entry, BetaLiquidQueue.Queue
deriving instance ToJson, FromJson for Block, Generator, Lava.Snapshot, Arbor.Species
deriving instance ToJson for Inventory

instance : FromJson Inventory where
  fromJson? j := do
    let count := fun key => match j.getObjVal? key with
      | .ok n => n.getNat?
      | .error _ => pure 0
    let snow ← match j.getObjVal? "snowLayers" with
      | .ok raw => fromJson? (α := Array (Fin 8 × Nat)) raw
      | .error _ => pure #[]
    let flora ← j.getObjValAs? (Array (Flora × Nat)) "flora" <|> pure #[]
    return {snowLayers := Std.HashMap.ofList snow.toList, flora := Std.HashMap.ofList flora.toList, air := ← j.getObjValAs? Nat "air", grass := ← j.getObjValAs? Nat "grass",
            dirt := ← j.getObjValAs? Nat "dirt", stone := ← j.getObjValAs? Nat "stone",
            wood := ← j.getObjValAs? Nat "wood", leaves := ← j.getObjValAs? Nat "leaves",
            planks := ← j.getObjValAs? Nat "planks", bedrock := ← j.getObjValAs? Nat "bedrock",
            dispenser := ← count "dispenser", chest := ← count "chest", ironOre := ← count "ironOre", coalOre := ← count "coalOre",
            furnace := ← count "furnace", redstoneOre := ← count "redstoneOre", cobble := ← count "cobble", goldOre := ← count "goldOre", diamondOre := ← count "diamondOre", workbench := ← count "workbench",
            ironBlock := ← count "ironBlock", goldBlock := ← count "goldBlock", diamondBlock := ← count "diamondBlock",
            obsidian := ← count "obsidian", netherrack := ← count "netherrack", gravel := ← count "gravel",
            mossyCobble := ← count "mossyCobble", skeletonSpawner := ← count "skeletonSpawner",
            zombieSpawner := ← count "zombieSpawner", spiderSpawner := ← count "spiderSpawner",
            fire := ← count "fire",
            glowstone := ← count "glowstone", soulSand := ← count "soulSand",
            sand := ← count "sand", sandstone := ← count "sandstone", glass := ← count "glass",
            bricks := ← count "bricks", clay := ← count "clay", wool := ← count "wool", ice := ← count "ice", lapisOre := ← count "lapisOre",
            spruceWood := ← count "spruceWood", birchWood := ← count "birchWood",
            spruceLeaves := ← count "spruceLeaves", birchLeaves := ← count "birchLeaves"}

inductive Direction where
  | north | east | south | west
  deriving Inhabited, ToJson, FromJson, BEq

def Direction.advance (d : Direction) (p : Pos) : Pos :=
  match d with
  | .north => {p with z := p.z - 1}
  | .east => {p with x := p.x + 1}
  | .south => {p with z := p.z + 1}
  | .west => {p with x := p.x - 1}

def Direction.right : Direction → Direction
  | .north => .east | .east => .south | .south => .west | .west => .north

def materials : Array Block := #[.grass, .dirt, .stone, .wood, .leaves, .planks, .chest, .ironOre, .coalOre, .furnace, .redstoneOre, .cobble, .goldOre, .workbench, .diamondOre, .ironBlock, .goldBlock, .diamondBlock, .obsidian, .netherrack, .gravel, .glowstone, .soulSand, .mossyCobble, .sand, .sandstone, .glass, .bricks, .clay, .wool, .ice, .dispenser, .lapisOre, .spruceWood, .birchWood, .spruceLeaves, .birchLeaves, .flora .tallGrass, .flora .fern, .flora .dryBush, .flora .dandelion, .flora .rose, .flora .brownMushroom, .flora .redMushroom, .flora .reeds, .flora .cactus, .flora .pumpkinSouth, .snowLayer 0]

def blockName : Block → String
  | .snowLayer _ => "Snow layer"
  | .flora f => f.title
  | .air => "Air" | .grass => "Grass" | .dirt => "Dirt" | .stone => "Stone" | .cobble => "Cobblestone"
  | .wood => "Wood" | .leaves => "Leaves" | .planks => "Planks" | .bedrock => "Bedrock"
  | .workbench => "Crafting Table"
  | .dispenser => "Dispenser"
  | .chest => "Chest" | .redstoneOre => "Redstone ore" | .goldOre => "Gold ore" | .diamondOre => "Diamond ore"
  | .ironOre => "Iron ore" | .coalOre => "Coal ore" | .furnace => "Furnace" | .farmland => "Farmland"
  | .mossyCobble => "Moss stone" | .skeletonSpawner => "Skeleton spawner"
  | .zombieSpawner => "Zombie spawner" | .spiderSpawner => "Spider spawner"
  | .fire => "Fire"
  | .glowstone => "Glowstone" | .soulSand => "Soul sand"
  | .sand => "Sand" | .sandstone => "Sandstone" | .glass => "Glass" | .bricks => "Bricks" | .clay => "Clay" | .wool => "Wool" | .ice => "Ice" | .lapisOre => "Lapis lazuli ore"
  | .obsidian => "Obsidian" | .netherrack => "Netherrack" | .gravel => "Gravel"
  | .lava => "Lava" | .lavaFlow .. => "Flowing lava"
  | .ironBlock => "Block of iron" | .goldBlock => "Block of gold" | .diamondBlock => "Block of diamond"
  | .water => "Water" | .flowing .. => "Flowing water"
  | .spruceWood => "Spruce wood" | .birchWood => "Birch wood"
  | .spruceLeaves => "Spruce leaves" | .birchLeaves => "Birch leaves"

structure PortalFrame where
  base : Pos
  alongX : Bool
  deriving BEq, DecidableEq, Repr, Inhabited, ToJson, FromJson

def portalChargeSteps : Nat := 203

structure DimensionLayer where
  betaStill : Option (Array (Int × Int × Int)) := none
  ranged : Arrows.State := {}
  generator : Generator
  edits : Array (Pos × Block) := #[]
  portals : Array PortalFrame := #[]
  spawnPoint : Pos
  oreVeinsReady : Bool := true
  torches : Array Torches.Torch := #[]
  circuitParts : Redstone.Layout := #[]
  rails : Rails.Layout := {}
  carts : Array Rails.Cart := #[]
  boats : Array Boats.Hull := #[]
  pigs : Pigs.State := {}
  cages : Array DungeonActors.Cage := #[]
  residents : Array DungeonActors.Resident := #[]
  residentSerial : Nat := 0
  spider : Option Spider.Mob := none
  cows : Grazers.State := {}
  sheep : Option Grazers.State := none
  creatures : Creatures.State := {}
  deathPoses : Array DeathPose.Pose := #[]
  drops : Array Drops.Item := #[]
  chests : Chests.Table := #[]
  furnaces : Furnaces.Table := #[]
  crops : Array (Pos × Fin 8) := #[]
  saplings : Array (Pos × Bool) := #[]

  leafDecay : Option (Array (Int × Int × Int)) := none
  saplingSpecies : Option (Array (Pos × Arbor.Species)) := none
  farmland : Array (Pos × Fin 8) := #[]
  farmTime : Nat := 0
  clearedGrass : Array Pos := #[]
  lavaPending : Option Lava.Snapshot := none
  randomTickSeed : UInt32 := 1
  randomTickWarm : Bool := false
  waterActive : Option (Array Pos) := none
  waterPending : Option (Array Pos) := none
  waterDelays : Option (Array Nat) := none
  deriving Inhabited, ToJson, FromJson

structure Session where
  betaHellEnabled : Bool := false
  hellLight : HellLight.Field := {}
  hellLoaded : Option (Std.HashSet (Int × Int)) := none
  dungeonChunks : Option DungeonVisits := none
  protectedBetaColumns : Std.HashSet (Int × Int) := ∅
  betaLoaded : Std.HashSet (Int × Int) := ∅
  betaDecorationRng : Option Nat := none
  betaLiquidQueue : Option BetaLiquidQueue.Queue := none
  protectedSnowColumns : Std.HashSet (Int × Int) := ∅
  protectedFloraColumns : Std.HashSet (Int × Int) := ∅
  protectedTreeColumns : Std.HashSet (Int × Int) := ∅
  dungeonAnchor : Option (Int × Int) := none
  hook : Option Fishing.Hook := none
  portals : Array PortalFrame := #[]
  otherDimension : Option DimensionLayer := none
  portalTicks : Nat := 0
  portalLocked : Bool := false
  torches : Array Torches.Torch := #[]
  circuit : Redstone.Circuit := {}
  game : Game := Game.initial
  oreVeinsReady : Bool := false
  railOrigin : Option Pos := none
  earned : List String := []
  defeatedWalkers : Nat := 0
  player : Pos := ⟨4, surface 4 3 + 1, 3⟩
  facing : Direction := .south
  aim : Int := 0
  firstPerson : Bool := true
  yaw : Int := 145
  pitch : Int := -9
  slot : Nat := 0
  armour : Array Crafting.Stack := Armour.blank
  armourCarry : Nat := 0
  health : Nat := 20
  airTicks : Nat := Breath.capacity
  drownTicks : Nat := 0
  deaths : Nat := 0
  apples : Nat := 0
  pickWear : Nat := 0
  stoneWear : Nat := 0
  worldTime : Nat := 30000
  rails : Rails.Layout := {}
  carts : Array Rails.Cart := #[]
  cartExhaust : Array FurnaceCart.Exhaust := #[]
  ridingCart : Option Nat := none
  boats : Array Boats.Hull := #[]
  ridingBoat : Option Nat := none
  pigs : Pigs.State := {}
  cages : Array DungeonActors.Cage := #[]
  residents : Array DungeonActors.Resident := #[]
  residentSerial : Nat := 0
  spider : Option Spider.Mob := none
  cows : Grazers.State := {}
  sheep : Grazers.State := {}
  ranged : Arrows.State := {}
  creatures : Creatures.State := {}
  deathPoses : Array DeathPose.Pose := #[]
  drops : Array Drops.Item := #[]
  body : Option Physics.Body := none
  crafting : Crafting.WorkbenchState := {}
  chests : Chests.Table := #[]
  furnaces : Furnaces.Table := #[]
  crops : Array (Pos × Fin 8) := #[]
  saplings : Array (Pos × Bool) := #[]

  fallQueue : List Pos := []

  saplingSpecies : Array (Pos × Arbor.Species) := #[]
  farmland : Array (Pos × Fin 8) := #[]
  farmTime : Nat := 0
  clearedGrass : Array Pos := #[]
  spawnPoint : Pos := ⟨4, surface 4 3 + 1, 3⟩

  openCart : Option Nat := none
  openChest : Option Pos := none
  chestOwners : Option Chests.View := none
  openFurnace : Option Pos := none
  openBench : Option Pos := none
  hurtTicks : Nat := 0
  hurtSide : Int := 1
  hurtCamera : LivingImpact.Camera := {}
  railRevision : Nat := 0
  railChecked : Option (Nat × Nat × Nat) := none
  lavaSchedule : Option Lava.Schedule := none
  randomTickSeed : UInt32 := 1
  randomTickWarm : Bool := false
  waterQueue : Option Flow.Queue := none

  liquidEditRevision : Nat := 0
  waterRevision : Nat := 0
  cageLight : Option (Pos × Nat × Nat × ByteArray) := none
  groundRevision : Nat := 0
  pickups : Nat := 0
  message : String := "Mine the trunk beside you to collect wood."

def cartMeetsBoat (rails : Rails.Layout) (cart : Rails.Cart) (hull : Boats.Hull) : Bool :=
  let (x,z) := cart.xy rails
  let y := cart.height rails
  (x-hull.x).natAbs < Boats.radius+450 && (z-hull.z).natAbs < Boats.radius+450 &&
    y < hull.y+Boats.height && hull.y < y+650

def Session.withRailPower (s : Session) (rails : Rails.Layout) : Session :=
  {s with rails, railRevision := if rails.charged == s.rails.charged then s.railRevision else s.railRevision+1}

def Session.notifyRailNeighbors (s : Session) (cell : Pos) : Session :=
  s.withRailPower (RailPower.blockChanged s.rails s.circuit cell)

def Session.hasTorch (s : Session) (p : Pos) : Bool := s.torches.any (·.cell == p)

def Session.canReach (s : Session) (p : Pos) (blocks : Nat) : Bool :=
  let (x,y,z) := (s.body.getD (Physics.spawn s.player)).eye
  let gap := fun eye cell => max (0:Int) (max (1000*cell-eye) (eye-1000*(cell+1)))
  let dx := gap x p.x
  let dy := gap y p.y
  let dz := gap z p.z
  let limit := 1000*(blocks : Int)
  dx*dx+dy*dy+dz*dz < limit*limit

def Session.inReach (s : Session) (p : Pos) : Bool := s.canReach p Sight.blockReach

def Session.canUseChest (s : Session) (p : Pos) : Bool :=
  s.health > 0 && (s.game.world.get p == .chest || s.game.world.get p == .dispenser) &&
    (Chests.view s.game.world p).lidsClear s.game.world && s.inReach p &&
    (s.game.world.get p == .chest || Sight.clear s.game.world (s.body.getD (Physics.spawn s.player)).eye
      (1000*p.x+500,1000*p.y+500,1000*p.z+500) 1 true)

def Session.chestView (s : Session) (p : Pos) : Chests.View :=
  s.chestOwners.getD (Chests.view s.game.world p)

def Session.dispenserOpen (s : Session) : Bool :=
  s.openChest.any fun p => s.game.world.get p == .dispenser

private def Session.tileInRange (s : Session) (p : Pos) : Bool :=
  let (x,y,z) := (s.body.getD (Physics.spawn s.player)).eye
  let dx := x-(1000*p.x+500)
  let dy := y-(1000*p.y+500)
  let dz := z-(1000*p.z+500)
  s.health > 0 && dx*dx+dy*dy+dz*dz ≤ 64000000

def Session.cartInRange (s : Session) (i : Nat) : Bool := Id.run do
  let some cart := s.carts[i]? | return false
  if s.health == 0 || cart.cargo.isNone then return false
  let (x,y,z) := (s.body.getD (Physics.spawn s.player)).eye
  let m := CartMotion.state s.rails cart
  let dx := x.toInt64.toFloat/1000-m.x
  let dy := y.toInt64.toFloat/1000-m.y
  let dz := z.toInt64.toFloat/1000-m.z
  return dx*dx+dy*dy+dz*dz ≤ 64

def Session.storageInRange (s : Session) (p : Pos) : Bool :=
  (s.chestView p).usable fun pos kind => s.game.world.get pos == kind && s.tileInRange pos

def Session.canUseStation (s : Session) (p : Pos) (kind : Block) : Bool :=
  s.health > 0 && s.game.world.get p == kind && s.inReach p &&
    Sight.clear s.game.world (s.body.getD (Physics.spawn s.player)).eye
      (1000*p.x+500,1000*p.y+500,1000*p.z+500) 1 true

def Session.canUseFurnace (s : Session) (p : Pos) := s.game.world.get p == .furnace && s.tileInRange p

private def Session.benchInRange (s : Session) (p : Pos) : Bool :=
  let (x,y,z) := (s.body.getD (Physics.spawn s.player)).eye
  let delta := fun (mm tile : Int) => mm.toInt64.toFloat / 1000 - (tile.toInt64.toFloat + 0.5)
  let dx := delta x p.x
  let dy := delta y p.y
  let dz := delta z p.z
  s.health > 0 && dx*dx + dy*dy + dz*dz ≤ 64

def Session.atBench (s : Session) : Bool :=
  s.openBench.any fun p => s.game.world.get p == .workbench && s.benchInRange p

theorem Session.atBench_world_frame (s : Session) (p : Pos) (opened : s.openBench = some p)
    (w : World) (same : w.get p = s.game.world.get p) :
    ({s with game := {s.game with world := w}} : Session).atBench = s.atBench := by
  simp [Session.atBench, opened, same, Session.benchInRange]

def Session.hasSapling (s : Session) (soil : Pos) : Bool := s.saplings.any (·.1 == soil)

def Session.target (s : Session) : Pos :=
  s.facing.advance {s.player with y := s.player.y + s.aim}

def Session.withResident (s : Session) (i : Nat) (walker skeleton spider : Session → Session) : Session := Id.run do
  let some m := s.residents[i]? | return s
  let (after,occupant) := match m.mob with
    | .walker w =>
      let n := walker {s with creatures := {s.creatures with mob := some w}}
      ({n with creatures := s.creatures},n.creatures.mob.map DungeonActors.Mob.walker)
    | .skeleton k =>
      let n := skeleton {s with ranged := {s.ranged with skeleton := some k}}
      ({n with ranged := {n.ranged with skeleton := s.ranged.skeleton,spawnWait := s.ranged.spawnWait}},
       n.ranged.skeleton.map DungeonActors.Mob.skeleton)
    | .spider a =>
      let n := spider {s with spider := some a}
      ({n with spider := s.spider},n.spider.map DungeonActors.Mob.spider)
  return {after with residents := match occupant with
    | none => s.residents.eraseIdx! i | some updated => s.residents.set! i {m with mob := updated}}

def canStand (w : World) (p : Pos) : Bool :=
  (w.get p).passable && (w.get {p with y := p.y + 1}).passable &&
  !(w.get {p with y := p.y - 1}).passable

theorem overworld_spawn_safe (seed : Nat) :
    canStand (World.generated (.overworld seed)) (World.spawnFor (.overworld seed)) = true := by
  change canStand (World.generated (.overworld seed)) ⟨4,surface 4 3+1,3⟩ = true
  unfold canStand
  rw [World.starter_terrain _ _ (by decide) (by decide),
      World.starter_terrain _ _ (by decide) (by decide),
      World.starter_terrain _ _ (by decide) (by decide)]
  decide

def landing (w : World) (p : Pos) (fuel : Nat) : Option Pos :=
  if canStand w p then some p else
    match fuel with
    | 0 => none
    | n + 1 =>
      if (w.get p).passable && (w.get {p with y := p.y + 1}).passable then
        landing w {p with y := p.y - 1} n
      else none

theorem landing_safe {w : World} {p q : Pos} {fuel : Nat}
    (h : landing w p fuel = some q) : canStand w q = true := by
  induction fuel generalizing p with
  | zero =>
    simp only [landing] at h
    split at h <;> simp_all
  | succ fuel ih =>
    simp only [landing] at h
    split at h
    · simp_all
    · split at h
      · exact ih h
      · contradiction

def walk (s : Session) (d : Direction) : Session := Id.run do
  let dest := d.advance s.player
  let w := s.game.world
  let next := if (w.get dest).passable then landing w dest (dest.y + 9).toNat
              else if (w.get {s.player with y := s.player.y + 2}).passable then
                landing w {dest with y := dest.y + 1} 0
              else none
  match next with
  | some p => return {s with player := p, facing := d, message := ""}
  | none => return {s with facing := d, message := "Path blocked. Mine a block or turn."}

def Session.chestState (s : Session) : ChestSpill.State := ⟨s.chests,s.openChest,s.drops,s.furnaces,s.openFurnace,s.chestOwners⟩

private def Session.wakeEdits (s : Session) (w : World) (sites : List Pos) : Option Flow.Queue :=
  s.waterQueue.map fun q => sites.foldl (fun pending p =>
    if s.game.world.get p == w.get p then pending else Flow.wakeEdit pending w p (s.game.world.get p) (w.get p)) q

def Session.wakeLava (s : Session) (w : World) (sites : List Pos) : Option Lava.Schedule :=
  s.lavaSchedule.map fun schedule => sites.foldl (fun pending p =>
    if s.game.world.get p == w.get p then pending else pending.notify w p) schedule

def Session.ruleCandidate (s : Session) (rule : Rule) (g : Game) : Session :=
  let updated := if s.chests.isEmpty && s.openChest.isNone && s.furnaces.isEmpty && s.openFurnace.isNone then s.chestState
                 else (ChestSpill.execute rule s.game s.chestState).2
  {s with game := g, lavaSchedule := s.wakeLava g.world rule.writes, waterQueue := s.wakeEdits g.world rule.writes, chests := updated.chests, openChest := updated.opened, chestOwners := updated.opened.bind (fun _ => s.chestOwners), furnaces := updated.furnaces, openFurnace := updated.furnace, drops := updated.drops}

@[simp] theorem Session.ruleCandidate_game (s : Session) (r : Rule) (g : Game) : (s.ruleCandidate r g).game = g := rfl

def interact (s : Session) (a : Action) : Session :=
  let next := step s.game a
  let message := match a with
    | .mine p => if next.mined > s.game.mined then "Mined " ++ blockName (s.game.world.get p)
                 else "Nothing mineable in the selected cell."
    | .place _ b => if next.placed > s.game.placed then "Placed " ++ blockName b
                    else "Placement needs an empty cell and a block in the selected slot."
    | .craft => if next.crafted > s.game.crafted then "Crafted 4 planks"
                else "Crafting needs one wood."
  let updated := ChestSpill.observe s.chestState s.game a
  let sites := match a with
    | .mine p | .place p _ => [p]
    | .craft => []
  {s with game := next, message, chests := updated.chests, openChest := updated.opened, chestOwners := updated.opened.bind (fun _ => s.chestOwners), furnaces := updated.furnaces, openFurnace := updated.furnace,
          drops := updated.drops, lavaSchedule := s.wakeLava next.world sites, waterQueue := s.wakeEdits next.world sites}

def command (s : Session) (input : String) : Session :=
  match input with
  | "north" => walk s .north | "south" => walk s .south
  | "west" => walk s .west | "east" => walk s .east
  | "camera" => {s with firstPerson := !s.firstPerson, message := ""}
  | "forward" => walk s s.facing
  | "back" => {walk s s.facing.right.right with facing := s.facing}
  | "turn" => {s with facing := s.facing.right}
  | "turnLeft" => {s with facing := s.facing.right.right.right}
  | "up" => {s with aim := min 2 (s.aim + 1)}
  | "down" => {s with aim := max (-1) (s.aim - 1)}
  | "mine" => interact s (.mine s.target)
  | "place" => interact s (.place s.target (materials[s.slot]?.getD .grass))
  | "craft" => interact s .craft
  | "pair" =>
    let next := craftPair.exec s.game
    {s with game := next, message := if next.crafted > s.game.crafted then "Crafted 8 planks"
                                      else "Batch crafting needs two wood."}
  | _ => match input.toNat? with
    | some n => if n ≥ 1 && n ≤ materials.size then {s with slot := n-1} else s
    | none => s

structure Save where
  betaStill : Option (Array (Int × Int × Int)) := none
  betaHellEnabled : Bool := false
  hellLight : HellLight.Field := {}
  hellLoaded : Option (Array (Int × Int)) := none
  dungeonChunks : Option (Array (Int × Int)) := none
  protectedBetaColumns : Option (Array (Int × Int)) := none
  betaLoaded : Option (Array (Int × Int)) := none
  betaDecorationRng : Option Nat := none
  betaLiquidQueue : Option BetaLiquidQueue.Queue := none
  protectedSnowColumns : Option (Array (Int × Int)) := none
  protectedFloraColumns : Option (Array (Int × Int)) := none
  protectedTreeColumns : Option (Array (Int × Int)) := none
  portals : Array PortalFrame := #[]
  otherDimension : Option DimensionLayer := none
  portalTicks : Nat := 0
  portalLocked : Bool := false
  generator : Generator := .legacy
  version : Nat
  edits : Array (Pos × Block)
  inventory : Inventory
  mined : Nat
  placed : Nat
  crafted : Nat
  player : Pos
  facing : Direction
  aim : Int
  slot : Nat
  firstPerson : Bool := false
  yaw : Int := 145
  pitch : Int := -9
  armour : Array Crafting.Stack := Armour.blank
  armourCarry : Nat := 0
  health : Nat := 20
  hurtCamera : Option LivingImpact.Camera := none
  airTicks : Nat := Breath.capacity
  drownTicks : Nat := 0
  deaths : Nat := 0
  apples : Nat := 0
  pickWear : Nat := 0
  stoneWear : Nat := 0
  worldTime : Nat := 30000
  rails : Rails.Layout := {}
  carts : Array Rails.Cart := #[]
  ridingCart : Option Nat := none
  boats : Array Boats.Hull := #[]
  ridingBoat : Option Nat := none
  pigs : Pigs.State := {}
  cages : Array DungeonActors.Cage := #[]
  residents : Array DungeonActors.Resident := #[]
  residentSerial : Nat := 0
  spider : Option Spider.Mob := none
  cows : Grazers.State := {}
  sheep : Grazers.State := {}
  ranged : Arrows.State := {}
  creatures : Creatures.State := {}
  deathPoses : Array DeathPose.Pose := #[]
  drops : Array Drops.Item := #[]
  body : Option Physics.Body := none
  crafting : Crafting.WorkbenchState := {}
  chests : Chests.Table := #[]
  furnaces : Furnaces.Table := #[]
  crops : Array (Pos × Fin 8) := #[]
  saplings : Array (Pos × Bool) := #[]

  leafDecay : Option (Array (Int × Int × Int)) := none
  saplingSpecies : Option (Array (Pos × Arbor.Species)) := none
  farmland : Array (Pos × Fin 8) := #[]
  farmTime : Nat := 0
  clearedGrass : Array Pos := #[]
  spawnPoint : Pos := ⟨4, surface 4 3 + 1, 3⟩
  lavaPending : Option Lava.Snapshot := none
  randomTickSeed : UInt32 := 1
  randomTickWarm : Bool := false
  waterActive : Option (Array Pos) := none
  waterPending : Option (Array Pos) := none
  waterDelays : Option (Array Nat) := none
  oreVeinsReady : Bool := false
  earned : List String := []
  defeatedWalkers : Nat := 0
  benchPos : Option Pos := none
  durabilityVersion : Nat := 0
  waterRouting : Nat := 0
  torches : Array Torches.Torch := #[]
  circuitParts : Redstone.Layout := #[]
  deriving ToJson, FromJson

theorem unpack_address (p : Pos) : unpack p.chunk p.offset = p := by
  rcases p with ⟨x,y,z⟩
  simp only [unpack, Pos.chunk, Pos.offset, Pos.mk.injEq]
  omega

def Session.save (s : Session) : Save := Id.run do
  let mut edits := #[]
  for (k, chunk) in s.game.world.chunks do
    for (i, b) in chunk do
      edits := edits.push (unpack k i, b)
  return {
    version := 1
    betaStill := some s.game.world.betaStill.toArray
    portals := s.portals, otherDimension := s.otherDimension, portalTicks := s.portalTicks, portalLocked := s.portalLocked
    betaHellEnabled := s.betaHellEnabled
    hellLight := s.hellLight
    hellLoaded := s.hellLoaded.map (·.toArray)
    dungeonChunks := s.dungeonChunks.map (·.order)
    protectedBetaColumns := some s.protectedBetaColumns.toArray
    betaLoaded := some s.betaLoaded.toArray, betaDecorationRng := s.betaDecorationRng, betaLiquidQueue := s.betaLiquidQueue
    protectedSnowColumns := some s.protectedSnowColumns.toArray
    protectedFloraColumns := some s.protectedFloraColumns.toArray
    protectedTreeColumns := some s.protectedTreeColumns.toArray
    generator := s.game.world.generator
    edits
    inventory := s.game.inventory
    mined := s.game.mined
    placed := s.game.placed
    crafted := s.game.crafted
    player := s.player
    facing := s.facing
    aim := s.aim
    slot := s.slot
    firstPerson := true
    yaw := s.yaw % 360
    pitch := max (-85) (min 85 s.pitch)
    armour := s.armour, armourCarry := s.armourCarry
    hurtCamera := if s.hurtCamera.remaining > 0 then some s.hurtCamera else none
    health := s.health
    airTicks := s.airTicks
    drownTicks := s.drownTicks
    deaths := s.deaths
    apples := s.apples
    pickWear := s.pickWear
    stoneWear := s.stoneWear
    worldTime := s.worldTime
    rails := s.rails
    carts := s.carts
    ridingCart := s.ridingCart
    boats := s.boats
    ridingBoat := s.ridingBoat
    cages := s.cages
    residents := s.residents
    residentSerial := s.residentSerial
    spider := s.spider
    cows := s.cows
    sheep := s.sheep
    pigs := s.pigs
    ranged := s.ranged
    creatures := s.creatures
    deathPoses := s.deathPoses
    drops := s.drops
    body := s.body
    crafting := s.crafting
    chests := s.chests
    furnaces := s.furnaces
    farmland := s.farmland
    clearedGrass := s.clearedGrass
    farmTime := s.farmTime
    crops := s.crops
    saplings := s.saplings
    leafDecay := some s.game.world.leafDecay.toArray
    saplingSpecies := some s.saplingSpecies
    spawnPoint := s.spawnPoint
    oreVeinsReady := s.oreVeinsReady
    earned := s.earned
    defeatedWalkers := s.defeatedWalkers
    lavaPending := s.lavaSchedule.map Lava.Schedule.snapshot
    randomTickWarm := s.randomTickWarm, randomTickSeed := s.randomTickSeed
    waterActive := s.waterQueue.map (·.active.points)
    waterPending := s.waterQueue.map Flow.Queue.toArray
    waterDelays := s.waterQueue.map Flow.Queue.delays
    benchPos := s.openBench
    durabilityVersion := 2
    waterRouting := 1
    torches := s.torches, circuitParts := s.circuit.parts }

private def Save.restoreQueue (v : Save) : Option Flow.Queue :=
  if v.waterRouting == 1 then v.waterPending.map (fun points => Flow.Queue.restore points v.waterDelays v.waterActive) else none

def Save.restoredCart (v : Save) : Option Nat := if v.ridingBoat.isSome then none else v.ridingCart

private def Save.plots (v : Save) (w : World) : Array (Pos × Fin 8) := Id.run do
  let mut levels : Std.HashMap (Int × Int × Int) (Fin 8) := ∅
  for (p,m) in v.farmland do
    let k := (p.x,p.y,p.z)
    levels := levels.insert k m

  let mut farmland := #[]
  for (chunk,edits) in w.chunks do
    for (offset,b) in edits do
      if b != .farmland then continue
      let p := Pos.mk (chunk.1*16+offset%16) (chunk.2.1*16+offset/16%16) (chunk.2.2*16+offset/256)
      farmland := farmland.push (p,levels.getD (p.x,p.y,p.z) 0)
  return farmland

private def Save.priorColumns (_v : Save) (saved : Option (Array (Int × Int))) : Std.HashSet (Int × Int) :=
  .ofList (saved.getD #[]).toList

private def Save.snowProtection (v : Save) : Std.HashSet (Int × Int) :=
  match v.protectedSnowColumns with
  | some cols => .ofList cols.toList
  | none => (v.betaLoaded.getD #[]).foldl (fun set c => set.insert c) (v.priorColumns none)

def Save.restore (v : Save) : Except String Session := do
  if v.version != 1 then throw "Unsupported world version"
  let w := v.edits.foldl (fun w (p,b) => w.set p b) (World.generated v.generator)
  let w := {w with leafDecay := .ofList (v.leafDecay.getD #[]).toList, betaStill := .ofList (v.betaStill.getD #[]).toList}
  if !canStand w v.player || v.slot ≥ materials.size || v.aim < -1 || v.aim > 2 then
    throw "Invalid saved player state"
  return { portals := v.portals, otherDimension := v.otherDimension, portalTicks := min (portalChargeSteps-1) v.portalTicks, portalLocked := v.portalLocked,
           openBench := v.benchPos, torches := v.torches, circuit := DetectorRail.syncPower v.rails (Redstone.compile v.circuitParts), game := ⟨w, v.inventory, v.mined, v.placed, v.crafted⟩, player := v.player, oreVeinsReady := v.oreVeinsReady,
           earned := v.earned, defeatedWalkers := v.defeatedWalkers,
           hurtCamera := v.hurtCamera.getD {},
           armour := v.armour, armourCarry := v.armourCarry, health := min 20 v.health, airTicks := min Breath.capacity v.airTicks,
           drownTicks := min (Breath.interval-1) v.drownTicks, lavaSchedule := v.lavaPending.map Lava.Snapshot.restore, waterQueue := v.restoreQueue, randomTickWarm := v.randomTickWarm, randomTickSeed := v.randomTickSeed,
           deaths := v.deaths, apples := v.apples, pickWear := min (Tools.durability "default:pick_wood"-1) v.pickWear,
           stoneWear := min (Tools.durability "default:pick_stone"-1) v.stoneWear,
           betaHellEnabled := v.betaHellEnabled, hellLight := v.hellLight, hellLoaded := v.hellLoaded.map (fun a => .ofList a.toList),
           dungeonChunks := v.dungeonChunks.map DungeonVisits.restore, protectedBetaColumns := v.priorColumns v.protectedBetaColumns,
           betaLoaded := .ofList (v.betaLoaded.getD #[]).toList, betaDecorationRng := v.betaDecorationRng, betaLiquidQueue := v.betaLiquidQueue,
           protectedSnowColumns := v.snowProtection,
           protectedFloraColumns := v.priorColumns v.protectedFloraColumns,
           protectedTreeColumns := v.priorColumns v.protectedTreeColumns, worldTime := v.worldTime % 60000, rails := v.rails, carts := v.carts, ridingCart := v.restoredCart,
           boats := v.boats,ridingBoat := v.ridingBoat, ranged := v.ranged, creatures := v.creatures, deathPoses := v.deathPoses.filter (·.age < DeathPose.lifetime), pigs := v.pigs, cages := v.cages, residents := v.residents, residentSerial := v.residentSerial, spider := v.spider, cows := v.cows, sheep := v.sheep, drops := v.drops, crafting := v.crafting, chests := v.chests, furnaces := v.furnaces, crops := v.crops, saplings := v.saplings,
           saplingSpecies := (v.saplingSpecies.getD #[]).filter (fun e => v.saplings.any (·.1 == e.1)), farmland := v.plots w, farmTime := v.farmTime, clearedGrass := v.clearedGrass, spawnPoint := v.spawnPoint,
           body := v.body.bind fun b => if Physics.canOccupy w b && b.vy.natAbs ≤ 100000 then some b else none
           firstPerson := true, yaw := v.yaw % 360, pitch := max (-85) (min 85 v.pitch), facing := v.facing, slot := v.slot, aim := v.aim, message := "World loaded." }

theorem Session.save_earned (s : Session) : s.save.earned = s.earned := by rfl

theorem Save.restore_earned (v : Save) (s : Session) (h : v.restore = .ok s) :
    s.earned = v.earned := by
  unfold Save.restore at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · cases h
    · cases h; rfl

def Session.status (s : Session) : Json := Id.run do
  let g := s.game
  let forecast := craftPair.infer .wood (Bounds.exact g.inventory.wood)
  return Json.mkObj [
    ("position", toJson s.player), ("body", toJson s.body), ("health", toJson s.health),
    ("airTicks", toJson s.airTicks), ("drownTicks", toJson s.drownTicks),
    ("deaths", toJson s.deaths), ("apples", toJson s.apples), ("worldTime", toJson s.worldTime), ("facing", toJson s.facing), ("aim", toJson s.aim),
    ("firstPerson", toJson s.firstPerson), ("target", toJson (blockName (g.world.get s.target))), ("slot", toJson s.slot),
    ("slots", toJson (materials.map fun b => (blockName b, g.inventory b))),
    ("achievements", toJson ([Achievement.firstMine, .firstBuild, .carpenter].map (unlocked g))),
    ("message", toJson s.message), ("batchWood", toJson (forecast.lo, forecast.hi))]

end Voxel
