import Voxel.DetectorRail
import Voxel.Spawner
import Voxel.FieldDomains
import Voxel.Fishing
import Voxel.TheoremText
import Voxel.MiningInput
import Voxel.FixtureProofs
import Voxel.WorkbenchProofs
import Voxel.BucketProofs
import Voxel.ModelCheck
import Voxel.Specialize

namespace Voxel.FieldNotes

theorem active_contact_keeps_deadline (u : DetectorRail.Update) (p : Pos) (tick : Nat)
    (carts : Array Rails.CartKinematics) (active : u.rails.detectorActive p = true) :
    (DetectorRail.contact u p tick carts).rails.detectorTicks = u.rails.detectorTicks := by
  simp [DetectorRail.contact, active]

inductive Topic where
  | fishing | cookingFish | glowstone | lava | leaves | sticks | saplings | grass | mining | pickup | armour | torch | wire | rail
  | cart | boat | bucket | cow | pig | walker | ranged | jump | mods | search | placement | throwing | blocks | creatures | cellClicks | spawner | lapis | grazing | detector
  deriving BEq, DecidableEq, Inhabited, Repr

structure Page where
  title : String
  summary : String
  statement : TheoremText.Statement

def pages : Array Topic := #[.leaves,.sticks,.saplings,.grass,.mining,.pickup,.armour,.torch,.wire,
  .rail,.cart,.boat,.bucket,.cow,.pig,.walker,.ranged,.jump,.mods,.search,.placement,.throwing,.creatures,.blocks,.lava,.glowstone,.cookingFish,.fishing,.cellClicks,.spawner,.lapis,.grazing,.detector]

theorem pages_complete (topic : Topic) : topic ∈ pages.toList := by
  cases topic <;> simp [pages]

def page : Topic → Page
  | .detector => ⟨"Detector rails","A second cart crossing an active detector keeps the scheduled check. The rail checks every 20 game ticks while occupied. Watch both carts leave before the signal turns off.",theoremHover% active_contact_keeps_deadline⟩
  | .grazing => ⟨"Choosing a grazing spot","A wandering sheep samples ten positions and picks one with the highest grass and light score. Blue marks each sample on the map. Orange marks the chosen spot. Hover over q to compare each sample with the winner.",theoremHover% GrazerWander.chooseTarget_spec⟩
  | .lapis => ⟨"Mining lapis","A stone, iron or diamond pickaxe drops four to eight lapis lazuli. A wooden or gold pickaxe breaks the ore without a drop.",theoremHover% Survival.dig_lapis_drops⟩
  | .spawner => ⟨"Dungeon spawners","A cage can spawn up to four creatures in one tick. Six nearby creatures of its kind fill the cap. The example shows a ready skeleton cage with every spawn site clear.",theoremHover% Spawner.tick_capacity⟩
  | .cellClicks => ⟨"Moving stacks","Any sequence of ordinary clicks and drag deposits in a 36-slot pack and its crafting grid keeps the same total for each item and wear value. Count the items on the cursor too.",theoremHover% Workbench.replayClicks_conserves⟩
  | .fishing => ⟨"Reeling in a fish","Reeling during a bite releases one raw fish and clears the hook. The catch flies toward you and can be picked up like other dropped items.",theoremHover% Fishing.reel_fish⟩
  | .cookingFish => ⟨"Cooking fish","When a lit furnace finishes cooking a raw fish, it consumes the fish and produces one cooked fish. The finishing step uses no extra fuel item.",theoremHover% Furnaces.finish_fish⟩
  | .glowstone => ⟨"Glowstone harvest","Mining glowstone with a pickaxe releases two to four piles of dust. Breaking it with any other item releases none. Four dust in a square make one block.",theoremHover% Survival.glowstone_harvest⟩
  | .lava => ⟨"Cooling lava","Water above a lava source turns it into obsidian. Shallow currents cool to cobblestone. Deep and falling currents remain lava.",theoremHover% Lava.cooling_with_water_above⟩
  | .leaves => ⟨"Oak leaves","Shears drop one leaf block if they survive the cut. Otherwise, one of the twenty possible rolls drops a sapling. The other nineteen drop nothing.",theoremHover% Survival.dig_leaf_drops⟩
  | .sticks => ⟨"Making sticks","The survival recipe book has exactly one recipe for sticks. One plank above another makes four sticks.",theoremHover% Crafting.survival_stick_recipes⟩
  | .saplings => ⟨"Oak saplings","Growth requires a mature sapling, a light level of at least nine, and a successful growth roll. Space for the tree is checked separately.",theoremHover% Saplings.growth_requires⟩
  | .grass => ⟨"Grass spread","Five observations decide whether dirt turns to grass in a growth update: dirt, sufficient daylight, an uncovered cell, open sky, and a nearby grass donor.",theoremHover% Ground.spread_exact⟩
  | .mining => ⟨"Mining yield","After a successful dig, the total item count on the ground increases by the harvest yield and the contents spilled by a broken container.",theoremHover% Survival.dig_creates_yield⟩
  | .pickup => ⟨"Picking things up","For every item name and wear value, a pickup tick preserves the combined count in the pack and on the ground. This includes pickups that only partly fit.",theoremHover% Workbench.pickup_conserves_world⟩
  | .armour => ⟨"Armour","For any incoming hit and a valid damage remainder below 25, damage after armour is at most the incoming amount.",theoremHover% Armour.hit_damage_le⟩
  | .torch => ⟨"Taking a torch","A living player removing a reachable torch releases exactly one torch item and removes that fixture, even if the item joins an existing drop.",theoremHover% TorchItems.lift_one⟩
  | .wire => ⟨"Redstone dust","For any positive signal threshold, a wire reaches it exactly when there is a sufficiently short conducting path from an active source.",theoremHover% Redstone.powered_iff⟩
  | .rail => ⟨"Powered rail","Every energized rail has an active power source in the circuit. The source path can pass through linked powered rails.",theoremHover% RailPower.live_needs_source⟩
  | .cart => ⟨"Minecart damage","When struck by a living player on foot, a cart below the breaking threshold keeps its drops unchanged. A fatal hit removes the cart and releases one cart item.",theoremHover% Railway.recoverCart_loot⟩
  | .boat => ⟨"Boat wreckage","A fatal hit on a targeted boat removes its hull and adds its wreckage to the existing drops. The player must be alive and off the boat.",theoremHover% Boating.punch_break_drop⟩
  | .bucket => ⟨"Water buckets","A successful scoop or pour exchanges exactly one selected bucket. Every other item count and wear value in the pack is preserved.",theoremHover% Buckets.exchange⟩
  | .cow => ⟨"Milking a cow","Successful milking changes just the selected pack slot into a milk bucket. The cow, world, and stack on the cursor are preserved.",theoremHover% Cows.milk_preserves⟩
  | .pig => ⟨"Pig drops","A punch releases at most two porkchops. If it releases any, the pig has died.",theoremHover% Pigs.punch_yield⟩
  | .ranged => ⟨"Arrow flight","A projectile hits an actor only along an unobstructed segment. A wall at the entry face also stops the shot.",theoremHover% Arrows.visibleImpact_clear⟩
  | .walker => ⟨"Punching a walker","When the aim check misses, a punch leaves the walker's state unchanged.",theoremHover% Creatures.punch_miss⟩
  | .jump => ⟨"Jumping","While airborne and out of water, pressing jump gives the same vertical velocity on the next physics step as releasing it.",theoremHover% Physics.no_air_jump⟩
  | .blocks => ⟨"Block collision","You can pass through air, liquids, thin snow, fire, and small plants. Cacti and pumpkins stop movement. Hover over the block variable to see each case.",theoremHover% FieldDomains.passable_iff⟩
  | .creatures => ⟨"Creature death","Every creature death pose begins at age zero. Each update advances the pose by one tick. It disappears after 63 simulation ticks, including the final particles.",theoremHover% FieldDomains.death_duration⟩
  | .throwing => ⟨"Throwing an item","If a thrown item starts a flight step clear of solid terrain, its quarter-block body ends that step clear of solid terrain.",theoremHover% ThrowMotion.step_clear⟩
  | .placement => ⟨"Placing a block","When an occupied cell blocks placement, the entire session is preserved apart from its status message. You keep the block in your pack.",theoremHover% Survival.place_blocked⟩
  | .mods => ⟨"Rule analysis","For every starting inventory inside the supplied input range, removing redundant inventory tests leaves the entire rule result unchanged.",theoremHover% Rule.exec_specialize⟩
  | .search => ⟨"Model checking","Whenever the bounded search returns a trace, replaying that trace reaches a state that satisfies the requested goal.",theoremHover% ModelCheck.search_sound⟩

def adjacent (t : Topic) (step : Int) : Topic :=
  pages[((pages.toList.idxOf t : Int)+step).emod pages.size |>.toNat]!

private def itemTopic (name : String) : Option Topic :=
  if name == Fishing.rod then some .fishing
  else if name == Fishing.raw || name == Fishing.cooked then some .cookingFish
  else if name == Ranged.bow || name == Ranged.ammunition then some .ranged
  else if (Armour.identify name).isSome then some .armour
  else if name == Buckets.lava then some .lava
  else if Slots.bucketName name then some .bucket
  else match name with
    | "overworld:lapis_ore" | "overworld:lapis_lazuli" => some .lapis
    | "overworld:glowstone" | "overworld:glowstone_dust" => some .glowstone
    | "default:wood" | "default:stick" => some .sticks
    | "default:leaves" | "overworld:shears" => some .leaves
    | "default:sapling" => some .saplings
    | "carts:cart" | "carts:rail" => some .cart
    | "carts:detector_rail" => some .detector
    | "carts:powerrail" => some .rail
    | "boats:boat" => some .boat
    | "default:torch" => some .torch
    | _ => none

def context (s : Session) (yaw pitch : Int) (inventory : Bool)
    (hovered : Option Crafting.Stack := none) : Topic × String := Id.run do
  let item := Workbench.hotbarStack s
  if inventory then
    if let some stack := hovered then
      if let some topic := itemTopic stack.name then return (topic,"Under your cursor")
      if stack.count > 0 then return (.cellClicks,"Under your cursor")
    if let some topic := itemTopic item.name then return (topic,"In your inventory")
    return (.sticks,"At the crafting grid")
  if let some actor := Transport.target s yaw pitch true then
    match actor with
    | .cow => return (.cow,"Looking at a cow")
    | .sheep => return (.grazing,"Looking at a sheep")
    | .pig => return (.pig,"Looking at a pig")
    | .resident i => match s.residents[i]!.mob with
      | .spider _ => return (.creatures,"Looking at a dungeon spider")
      | .skeleton _ => return (.ranged,"Looking at a dungeon skeleton")
      | .walker _ => return (.walker,"Looking at a dungeon zombie")
    | .spider => return (.creatures,"Looking at a spider")
    | .skeleton => return (.ranged,"Looking at a skeleton")
    | .creature => return (.walker,"Looking at a walker")
    | .boat _ => return (.boat,"Looking at a boat")
    | .cart _ => return (.cart,"Looking at a minecart")
    | .torch _ => return (.torch,"Looking at a torch")
    | .rail p =>
      if s.rails.isDetectorRail p then return (.detector,"Looking at a detector rail")
      return (if s.rails.isPoweredRail p then .rail else .cart,"Looking at track")
  let eye := (Survival.body s).eye
  let mut closest : Option (Rat × Topic) := none
  for d in s.drops do
    let lo : Sight.Point := (d.x-182,d.y,d.z-182)
    let hi : Sight.Point := (d.x+182,d.y+370,d.z+182)
    if let some distance := Sight.hitBox s.game.world eye yaw pitch Sight.blockReachMm lo hi then
      if closest.all (fun h => distance < h.1) then
        closest := some (distance,if d.throwPhase.isSome then .throwing else .pickup)
  if let some (_,topic) := closest then return (topic,"Looking at a loose item")
  if Slots.bucketName item.name then return (.bucket,"Bucket in hand")
  match MiningInput.pick s yaw pitch with
  | .sapling _ => return (.saplings,"Looking at a sapling")
  | .circuit .. => return (.wire,"Looking at a circuit")
  | .terrain _ .skeletonSpawner | .terrain _ .zombieSpawner | .terrain _ .spiderSpawner =>
    return (.spawner,"Looking at a dungeon spawner")
  | .terrain _ .lapisOre => return (.lapis,"Looking at lapis ore")
  | .terrain _ .glowstone => return (.glowstone,"Looking at glowstone")
  | .terrain _ .leaves => return (.leaves,"Looking at oak leaves")
  | .terrain _ .workbench => return (.sticks,"Looking at a crafting table")
  | .terrain _ .grass | .terrain _ .dirt => return (.grass,"Looking at the ground")
  | .terrain .. => return (.blocks,"Block in reach")
  | _ => pure ()
  if let some topic := itemTopic item.name then return (topic,"In your hand")
  return (.pickup,"Field observations")

end Voxel.FieldNotes
