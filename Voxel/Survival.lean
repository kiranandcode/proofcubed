import Voxel.Reachability
import Voxel.DeathDrops
import Voxel.FarmRules
import Voxel.Placement

namespace Voxel.Survival

def body (s : Session) : Physics.Body := s.body.getD (Physics.spawn s.player)

private def withBag (s bag : Session) : Session :=
  {s with game := {s.game with inventory := bag.game.inventory}, crafting := bag.crafting,
          pickWear := bag.pickWear, stoneWear := bag.stoneWear, apples := bag.apples}

private def collect (w : World) (player : Physics.Body) (s : Session) : Session :=
  let r := Drops.tickReport w player s.drops s Workbench.pickup
  let earned := r.collected.foldl (fun acc stack => Milestones.record acc (.pickup stack.name)) s.earned
  {withBag s r.bag with drops := r.items, pickups := s.pickups+r.accepted, earned}

private def inputBody (s : Session) (i : Physics.Input) : Physics.Body :=
  let p := body s
  let onWalker := s.creatures.mob.any fun m =>
    p.y == m.body.y+Physics.height && (p.x-m.body.x).natAbs < 600 && (p.z-m.body.z).natAbs < 600
  if onWalker && i.jump && !p.jumpHeld then {p with vy := 8250} else p

private theorem inputBody_clear (s : Session) (i : Physics.Input)
    (h : Physics.canOccupy s.game.world (body s) = true) :
    Physics.canOccupy s.game.world (inputBody s i) = true := by
  unfold inputBody
  dsimp only
  split <;> exact h

private def travel (s : Session) (i : Physics.Input) : Physics.Result :=
  let boat := s.ridingBoat.bind fun index => s.boats[index]?.map Boats.seat
  let cart := s.ridingCart.bind fun index => s.carts[index]?.map (·.seat s.rails)
  match boat <|> cart with
  | some seat => if Physics.canOccupy s.game.world seat then ⟨seat,0,0⟩ else Physics.step s.game.world (inputBody s i) i
  | none => Physics.step s.game.world (inputBody s i) i

private theorem travel_clear (s : Session) (i : Physics.Input)
    (clear : Physics.canOccupy s.game.world (body s) = true) :
    Physics.canOccupy s.game.world (travel s i).body = true := by
  simp only [travel]
  split
  · split
    · assumption
    · exact Physics.step_clear _ _ _ (inputBody_clear _ _ clear)
  · exact Physics.step_clear _ _ _ (inputBody_clear _ _ clear)

def motion (s : Session) (i : Physics.Input) : Physics.Result × Creatures.Encounter :=
  let r := travel s i
  (r, Creatures.encounter s.game.world s.worldTime s.spawnPoint (body s) r.body i.yaw s.creatures (Rails.carrying s.carts .walker))

def breathing (s : Session) (p : Physics.Body) : Breath.Result :=
  Breath.step (Physics.eyeInWater s.game.world p) s.airTicks s.drownTicks

def injury (s : Session) (r : Physics.Result) (encounter : Creatures.Encounter) (breath : Breath.Result) :=
  let p := encounter.player.cell
  let burning := (s.game.world.get p).isLava || (s.game.world.get {p with y := p.y+1}).isLava
  let heat := if burning && s.worldTime % 25 == 0 then 4 else 0
  Armour.hit s.armour s.armourCarry (r.damage + encounter.damage + breath.damage + heat)

def armourAfter (s : Session) (i : Physics.Input) :=
  let (r,e) := motion s i
  (injury s r e (breathing s e.player)).cells

def standingCell (b : Physics.Body) : Pos :=
  let p := b.cell
  if b.grounded && b.y%1000 == 875 then {p with y := p.y+1} else p

def tick (s : Session) (i : Physics.Input) : Session :=
  if s.health == 0 then s else
    let (r, encounter) := motion s i
    let breath := breathing s encounter.player
    let hit := injury s r encounter breath
    let hp := s.health - hit.damage
    let moved := {s with
      ridingBoat := if hp == 0 then none else s.ridingBoat.filter fun idx => s.boats[idx]?.any fun hull =>
        let rider := Boats.seat hull
        encounter.player.x == rider.x && encounter.player.y == rider.y && encounter.player.z == rider.z
      body := some encounter.player
      worldTime := (s.worldTime+1)%60000
      creatures := encounter.state
      deathPoses := s.deathPoses.filterMap DeathPose.step
      player := if canStand s.game.world (standingCell encounter.player) then standingCell encounter.player else s.player
      armour := hit.cells
      armourCarry := hit.carry
      health := hp
      airTicks := breath.air
      drownTicks := breath.elapsed
      hurtTicks := if hp < s.health then 15 else s.hurtTicks-1
      hurtSide := if hp < s.health then encounter.side else s.hurtSide
      hurtCamera := if hp < s.health then
        LivingImpact.Camera.start encounter.player s.yaw (if encounter.damage > 0 then encounter.state.mob.map (·.body) else none) s.worldTime
        else s.hurtCamera.step
      deaths := if hp == 0 then s.deaths+1 else s.deaths
      message := if hp == 0 then "You died. Press R to respawn."
                 else if breath.damage > 0 then "Drowning! Swim up for air."
                 else if encounter.damage > 0 then "Creature attack! Press F to repel."
                 else if r.damage > 0 then s!"Fall damage: {r.damage}"
                 else if s.airTicks < Breath.capacity && breath.air == Breath.capacity then "Breath restored."
                 else s.message}
    if hp == 0 then DeathDrops.release s moved encounter.player
    else if s.drops.isEmpty then moved else collect s.game.world encounter.player moved

private def respawnCandidate (s : Session) := s.spawnPoint

def respawn (s : Session) : Session :=
  if s.health != 0 then s else
    let candidate := respawnCandidate s
    let p := if canStand s.game.world candidate then candidate else s.player
    {s with ridingBoat := none, ridingCart := none, health := 20, airTicks := Breath.capacity, drownTicks := 0, hurtTicks := 0, hurtCamera := {}, openCart := none, openChest := none, chestOwners := none, openFurnace := none, openBench := none, creatures := {}, player := p, body := some (Physics.spawn p), message := "Respawned."}

theorem respawn_preserves_world (s : Session) (dead : s.health = 0) :
    (respawn s).health = 20 ∧ (respawn s).airTicks = Breath.capacity ∧
    (respawn s).game = s.game ∧ (respawn s).crafting = s.crafting ∧
    (respawn s).deaths = s.deaths := by
  simp [respawn, dead]

theorem respawn_keeps_drops (s : Session) : (respawn s).drops = s.drops := by
  unfold respawn
  split <;> rfl

def repel (s : Session) : Session :=
  if s.health == 0 then s else
    let next := Creatures.repel s.game.world (body s) s.creatures
    {s with creatures := next,
            message := if next != s.creatures then "Creature repelled."
                       else "No creature in reach."}

def punch (s : Session) (yaw pitch : Int) : Session :=
  if s.health == 0 then s else
    let name := (Workbench.hotbarStack s).name
    let next := Creatures.punch s.game.world (body s) yaw pitch s.creatures (Tools.playerMelee name (body s).vy)
    let swung := if next != s.creatures then Workbench.wearPick s (Tools.combatWear name) else s
    match s.creatures.mob, next.mob with
    | some m, none => {swung with creatures := next, defeatedWalkers := s.defeatedWalkers+1,
                                  drops := Drops.spawn swung.drops m.body.cell "overworld:feather" ((hash (s.worldTime,m.body.x)).toNat%3),
                                  earned := Milestones.record swung.earned .killMonster,
                                  deathPoses := swung.deathPoses.push (DeathPose.start .walker m.body m.yaw)}
    | _, _ => {swung with creatures := next}

def punchPig (s : Session) (yaw pitch : Int) : Session := Id.run do
  if s.health == 0 then return s
  let some p := s.pigs.pig | return s
  let weapon := (Workbench.hotbarStack s).name
  let result := Pigs.punch s.game.world (body s) yaw pitch (Tools.playerMelee weapon (body s).vy) s.pigs
  if !result.landed then return s
  let worn := Workbench.wearPick s (Tools.combatWear weapon)
  let poses := if result.state.pig.isNone then worn.deathPoses.push (DeathPose.start .pig p.body p.yaw) else worn.deathPoses
  return {worn with pigs := result.state, deathPoses := poses, drops := Drops.spawn s.drops p.body.cell Pigs.raw result.meat}

def toss (s : Session) (all : Bool) : Session :=
  if s.health == 0 then s else
    let (bag, thrown) := Workbench.takeSelected s all
    if thrown.count == 0 then s else
      {withBag s bag with drops := Drops.toss s.drops (body s) s.yaw s.pitch s.worldTime thrown}

def closeInventory (s : Session) : Session :=
  let owned := #[s.crafting.held] ++ s.crafting.cells
  let drops := owned.foldl (fun ds => Drops.toss ds (body s) s.yaw s.pitch s.worldTime) s.drops
  {s with openCart := none, openChest := none, chestOwners := none, openFurnace := none, openBench := none, drops,
          crafting := {s.crafting with held := {}, cells := Crafting.emptyGrid, cursor := 0}}

def eat (s : Session) : Session :=
  if s.health == 0 then s
  else if s.apples == 0 then {s with message := "No apples."}
  else if s.health >= 20 then {s with message := "Health is full."}
  else Workbench.reconcile s {s with apples := s.apples-1, health := min 20 (s.health+4), message := "Ate an apple."}

def digStrength (s : Session) (b : Block) : Option Float32 :=
  let player := body s
  Tools.digStrength (Workbench.hotbarStack s).name b (Physics.eyeInWater s.game.world player) (!player.grounded)

def digMillis (s : Session) (b : Block) : Option Nat :=
  let player := body s
  let wet := Physics.eyeInWater s.game.world player
  (Tools.digTicks (Workbench.hotbarStack s).name b wet (!player.grounded)).map (· * 50)

abbrev inReach := Session.inReach

def openChest (s : Session) (p : Pos) : Session :=
  if s.canUseChest p then {s with openCart := none, openChest := some p, chestOwners := some (Chests.view s.game.world p), openFurnace := none, openBench := none}
  else {s with message := if s.game.world.get p == .dispenser then "Dispenser is out of reach." else "Chest is blocked or out of reach."}

def openFurnace (s : Session) (p : Pos) : Session :=
  if s.canUseStation p .furnace then {s with openFurnace := some p, openCart := none, openChest := none, chestOwners := none, openBench := none}
  else {s with message := "Furnace is blocked or out of reach."}

private def tableWindow (s : Session) (p : Pos) : Session :=
  {s with openBench := some p, openFurnace := none, openCart := none, openChest := none, chestOwners := none}

def openTable (s : Session) (p : Pos) : Session :=
  if s.canUseStation p .workbench then tableWindow s p
  else {s with message := "Crafting table is blocked or out of reach."}

def useStation (s : Session) (p : Pos) : Option Session :=
  match s.game.world.get p with
  | .workbench =>

    if s.health > 0 && s.inReach p then some (tableWindow s p) else none
  | .dispenser | .chest => some (openChest s p)
  | .furnace => some (openFurnace s p)
  | _ => none

private def anchorAfter (s : Session) (w : World) : Option {p : Pos // canStand w p = true} := Id.run do
  if h : canStand w s.player then return some ⟨s.player,h⟩
  let p := (body s).cell
  for (dx,dz) in [(0,0),(1,0),(-1,0),(0,1),(0,-1)] do
    let start := {p with x := p.x+dx, z := p.z+dz}
    match h : landing w start 384 with
    | some floor => return some ⟨floor,landing_safe h⟩
    | none => pure ()
    let up := {start with y := start.y+1}
    if h : canStand w up then return some ⟨up,h⟩
  if h : canStand w s.spawnPoint then return some ⟨s.spawnPoint,h⟩
  return none

private def updateSnow (w : World) (p d : Pos) : World :=
  let q : Pos := ⟨p.x+d.x,p.y+d.y,p.z+d.z⟩
  if (w.get q).isSnow && !(w.get {q with y := q.y-1}).supportsSnow then w.set q .air else w

private def snowAround (w : World) (p : Pos) : World :=
  [Pos.mk (-1) 0 0, ⟨1,0,0⟩, ⟨0,-1,0⟩, ⟨0,1,0⟩, ⟨0,0,-1⟩, ⟨0,0,1⟩].foldl (updateSnow · p ·) w

private def snowNeighbors (w : World) (a : Action) (changed : Bool) : World :=
  if !changed then w else
  match a with
  | .craft => w
  | .mine p | .place p _ => snowAround w p

private theorem snowAround_addressed (w : World) (p : Pos) (h : w.WellAddressed) :
    (snowAround w p).WellAddressed := by
  have visit (ds : List Pos) (out : World) (valid : out.WellAddressed) :
      (ds.foldl (updateSnow · p ·) out).WellAddressed := by
    induction ds generalizing out with
    | nil => exact valid
    | cons d ds ih =>
      apply ih
      unfold updateSnow
      dsimp only
      split
      · exact valid.set _ _
      · exact valid
  exact visit _ _ h

private theorem snowNeighbors_addressed (w : World) (a : Action) (changed : Bool) (h : w.WellAddressed) :
    (snowNeighbors w a changed).WellAddressed := by
  unfold snowNeighbors
  split
  · exact h
  · cases a with
    | craft => exact h
    | mine p | place p _ => exact snowAround_addressed w p h

private def edit (s : Session) (a : Action) : Session :=
  let after := interact s a
  let world := snowNeighbors after.game.world a (after.game.mined != s.game.mined || after.game.placed != s.game.placed)
  let rails := match a with
    | .mine p | .place p _ =>
      if s.game.world.get p != world.get p then RailPower.blockChanged after.rails after.circuit p else after.rails
    | .craft => after.rails
  let next := {after.withRailPower rails with game := {after.game with world}}
  match anchorAfter s next.game.world with
  | some anchor => {next with player := anchor, body := some (body s)}
  | none => {s with message := "No safe return point near this edit."}

def shearsSurvive (item : Crafting.Stack) : Bool :=
  item.name == "overworld:shears" && item.count > 0 && item.wear + 1 < Tools.durability item.name

def leafCount (sheared : Bool) (roll : Fin 20) : Nat :=
  if sheared || roll == 0 then 1 else 0

def leafRoll (s : Session) (p : Pos) : Fin 20 :=
  ⟨FarmRules.roll p s.game.mined 71 20, Nat.mod_lt _ (by decide)⟩

def minedItem (p : Pos) (b : Block) (sheared := false) (digNumber := 0) : String :=
  match b with
  | .snowLayer _ => "default:snowball"
  | .flora .tallGrass | .flora .fern => "farming:seed_wheat"
  | .glowstone => "overworld:glowstone_dust"
  | .gravel => if FarmRules.roll p digNumber 83 10 == 0 then "default:flint" else nodeName .gravel
  | .diamondOre => "default:diamond"
  | .redstoneOre => "redstone:dust"
  | .coalOre => "default:coal_lump"
  | .clay => "default:clay_lump" | .lapisOre => "overworld:lapis_lazuli"
  | .leaves => if sheared then nodeName .leaves else "default:sapling"
  | .spruceLeaves => if sheared then nodeName .spruceLeaves else "default:pine_sapling"
  | .birchLeaves => if sheared then nodeName .birchLeaves else "default:aspen_sapling"
  | other => nodeName other.minedBlock

def minedCount (p : Pos) (b : Block) (digNumber := 0) : Nat :=
  if b == .flora .dryBush then 0
  else if b == .flora .tallGrass || b == .flora .fern then (FarmRules.roll p digNumber 30 8 == 0).toNat
  else if b.isSpawner || b == .ice then 0
  else if b == .glowstone then 2 + FarmRules.roll p digNumber 89 3
  else if b == .redstoneOre then 4+(p.x+p.y+p.z).natAbs%2
  else if b == .lapisOre then 4 + FarmRules.roll p digNumber 21 5
  else if b == .clay then 4
  else if b == .glass then 0 else 1

def harvestYield (s : Session) (p : Pos) (b : Block) : Nat :=
  if Tools.harvests (Workbench.hotbarStack s).name b then
    if b.isLeaves then leafCount (shearsSurvive (Workbench.hotbarStack s)) (leafRoll s p) else minedCount p b s.game.mined
  else 0

theorem glowstone_harvest (s : Session) (p : Pos) :
    let count := harvestYield s p .glowstone
    if Tools.harvests (Workbench.hotbarStack s).name .glowstone then 2 ≤ count ∧ count ≤ 4
    else count = 0 := by
  simp only [harvestYield,minedCount]
  split <;> simp [FarmRules.roll,Block.isSpawner,Block.isLeaves] <;> omega

theorem bare_leaf_harvest (s : Session) (p : Pos) (plain : shearsSurvive (Workbench.hotbarStack s) = false) :
    minedItem p .leaves (shearsSurvive (Workbench.hotbarStack s)) = "default:sapling" ∧
    harvestYield s p .leaves = (if leafRoll s p == 0 then 1 else 0) := by
  simp [minedItem,harvestYield,leafCount,plain,Tools.harvests,Block.isLeaves]

theorem sheared_leaf_harvest (s : Session) (p : Pos) (sheared : shearsSurvive (Workbench.hotbarStack s) = true) :
    minedItem p .leaves (shearsSurvive (Workbench.hotbarStack s)) = "default:leaves" ∧ harvestYield s p .leaves = 1 := by
  simp [minedItem,harvestYield,leafCount,sheared,Tools.harvests,nodeName,Block.isLeaves]

theorem diamond_yield (s : Session) (p : Pos) :
    harvestYield s p .diamondOre =
      (if Tools.identify (Workbench.hotbarStack s).name == some (.pick,.steel) ||
          Tools.identify (Workbench.hotbarStack s).name == some (.pick,.diamond) then 1 else 0) := by
  simp only [harvestYield,Tools.harvests,minedCount]
  rfl

def survey (s : Session) (p : Pos) (b : Block) : Session :=
  if s.oreVeinsReady || b != .stone || terrain p != .stone then s else
    {s with game := {s.game with world := s.game.world.withOreVeins s.spawnPoint}, oreVeinsReady := true}

set_option maxRecDepth 4096 in
@[simp] theorem survey_mined (s : Session) (p : Pos) (b : Block) :
    (survey s p b).game.mined = s.game.mined := by unfold survey; split <;> rfl

@[simp] theorem survey_drops (s : Session) (p : Pos) (b : Block) :
    (survey s p b).drops = s.drops := by unfold survey; split <;> rfl

private theorem survey_wellFormed (s : Session) (p : Pos) (b : Block) (h : s.WellFormed) :
    (survey s p b).WellFormed := by
  unfold survey
  split
  · exact h
  · exact ⟨World.WellAddressed.withOreVeins _ h.addressed _,
      by simpa [canStand,World.withOreVeins_passable] using h.standing,h.slotValid,h.aimMin,h.aimMax⟩

def dig (s : Session) (p : Pos) : Session := Id.run do
  if s.health == 0 then return s
  if !inReach s p then return {s with message := "Block out of reach."}
  let b := s.game.world.get p
  if (digStrength s b).isNone then
    return {s with message := "Cannot dig here."}
  let next := edit s (.mine p)
  if next.game.mined == s.game.mined then return next
  let bag := Workbench.wearPick s (Tools.blockWear (Workbench.hotbarStack s).name b)
  let above : Pos := ⟨p.x,p.y+1,p.z⟩
  let drops := Drops.spawn next.drops p (minedItem p b (shearsSurvive (Workbench.hotbarStack s)) s.game.mined) (harvestYield s p b)
  return {survey (withBag next bag) p b with drops, fallQueue := above :: next.fallQueue}

def cartInCell (track : Rails.Layout) (c : Rails.Cart) (p : Pos) : Bool :=
  let (x,z) := c.xy track
  let y := c.height track

  x-490 ≤ 1000*(p.x+1) && 1000*p.x ≤ x+490 &&
  z-490 ≤ 1000*(p.z+1) && 1000*p.z ≤ z+490 &&
  y < 1000*(p.y+1) && 1000*p.y < y+700

def blockedPlacement (s : Session) (p : Pos) : Bool :=
  (Placement.fixtureBox s p).isSome || s.carts.any (fun c => cartInCell s.rails c p) ||
  s.boats.any (fun hull => hull.x-Boats.radius < 1000*(p.x+1) && 1000*p.x < hull.x+Boats.radius &&
      hull.z-Boats.radius < 1000*(p.z+1) && 1000*p.z < hull.z+Boats.radius &&
      hull.y < 1000*(p.y+1) && 1000*p.y < hull.y+Boats.height) ||
      Physics.overlapsCell (body s) p || s.pigs.pig.any (fun pig => Pigs.overlapsCell pig.body p) ||
      s.residents.any (fun r => r.mob.overlapsCell p) ||
      s.spider.any (fun m => Spider.overlaps m.body p) || s.cows.animal.any (fun cow => Grazers.overlapsCell Grazers.cowHeight cow.body p) || s.sheep.animal.any (fun a => Grazers.overlapsCell Grazers.cowHeight a.body p) || s.creatures.mob.any (fun m => Physics.overlapsCell m.body p)

def place (s : Session) (p : Pos) : Session := Id.run do
  if s.health == 0 then return s
  if !inReach s p then return {s with message := "Block out of reach."}
  if blockedPlacement s p then return {s with message := "That space is occupied."}
  let some b := Workbench.blockFor (Workbench.hotbarStack s).name
    | return {s with message := "Select a block in the hotbar."}
  if b.isSnow && !(s.game.world.get {p with y := p.y-1}).supportsSnow then return {s with message := "Snow needs solid ground."}
  if b == .chest && !Chests.canPlace s.game.world p then return {s with message := "Cannot join more than two chests."}
  let next := edit s (.place p b)
  if next.game.placed == s.game.placed then return next
  return withBag {next with fallQueue := (if b.falls then [p] else []) ++ next.fallQueue} (Workbench.consumeSelected s)

theorem place_blocked (s : Session) (p : Pos) (blocked : blockedPlacement s p = true) :
    {place s p with message := s.message} = s := by
  by_cases dead : s.health == 0 <;> by_cases far : !inReach s p <;> simp [place, dead, far, blocked]

theorem edits_out_of_reach (s : Session) (p : Pos) (far : inReach s p = false) :
    (dig s p).game = s.game ∧ (dig s p).crafting = s.crafting ∧ (dig s p).drops = s.drops ∧
    (place s p).game = s.game ∧ (place s p).crafting = s.crafting ∧ (place s p).drops = s.drops := by
  by_cases dead : s.health == 0 <;> simp [dig, place, dead, far]

private theorem edit_wellFormed (s : Session) (a : Action) (h : s.WellFormed) :
    (edit s a).WellFormed := by
  unfold edit
  dsimp only
  split
  · rename_i anchor _
    exact ⟨snowNeighbors_addressed _ _ _ (wellAddressed_step h.addressed a), anchor.property, h.slotValid, h.aimMin, h.aimMax⟩
  · exact ⟨h.addressed, h.standing, h.slotValid, h.aimMin, h.aimMax⟩

private theorem withBag_wellFormed (s bag : Session) (h : s.WellFormed) :
    (withBag s bag).WellFormed := ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

private theorem queue_wellFormed (s : Session) (q : List Pos) (h : s.WellFormed) :
    ({s with fallQueue := q} : Session).WellFormed := ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

private theorem requeue_wellFormed (s : Session) (d : Array Drops.Item) (q : List Pos) (h : s.WellFormed) :
    ({s with drops := d, fallQueue := q} : Session).WellFormed := ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

theorem place_wellFormed (s : Session) (p : Pos) (h : s.WellFormed) :
    (place s p).WellFormed := by
  unfold place
  dsimp only [Id.run, pure, Bind.bind]
  split
  · exact h
  · split
    · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
    · split
      · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
      · split
        · split
          · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
          · split
            · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
            · split
              · exact edit_wellFormed _ _ h
              · apply withBag_wellFormed
                apply queue_wellFormed
                exact edit_wellFormed _ _ h
        · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

private theorem updated_drops_wellFormed (s : Session) (d : Array Drops.Item) (h : s.WellFormed) :
    ({s with drops := d} : Session).WellFormed :=
  ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

theorem dig_wellFormed (s : Session) (p : Pos) (h : s.WellFormed) :
    (dig s p).WellFormed := by
  have he := edit_wellFormed s (.mine p) h
  unfold dig
  dsimp only [Id.run, pure, Bind.bind]
  split
  · exact h
  · split
    · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
    · split
      · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
      · split
        · exact he
        · apply requeue_wellFormed
          exact survey_wellFormed _ p _ (withBag_wellFormed _ _ he)

private theorem collect_balance (w : World) (p : Physics.Body) (s : Session) :
    Drops.quantity (collect w p s).drops + (collect w p s).pickups =
      Drops.quantity s.drops + s.pickups := by
  let r := Drops.tickReport w p s.drops s Workbench.pickup
  have h : Drops.quantity r.items + r.accepted = Drops.quantity s.drops :=
    Drops.tick_quantity _ _ _ _ _
  change Drops.quantity r.items + (s.pickups+r.accepted) = _
  omega

theorem tick_drop_balance (s : Session) (i : Physics.Input) :
    Drops.quantity (tick s i).drops + (tick s i).pickups = Drops.quantity s.drops + s.pickups +
      (if s.health > 0 && (tick s i).health == 0 then ChestSpill.count (DeathDrops.ownedWith s (armourAfter s i)) else 0) := by
  unfold tick
  split
  · rename_i dead
    simp [beq_iff_eq.mp dead]
  · rename_i alive
    have hp : s.health > 0 := by simpa [Nat.pos_iff_ne_zero] using alive
    dsimp only
    split
    · rename_i fatal
      simp [DeathDrops.release,DeathDrops.emit_count,armourAfter,hp,fatal,Nat.add_comm,Nat.add_assoc]
    · rename_i live
      split
      · simp [live]
      · simpa [collect,withBag,live] using collect_balance s.game.world (motion s i).2.player _

def looseAndPacked (s : Session) (name : String) (wear : Nat) :=
  Slots.stock (Workbench.items s) name wear + Drops.quantityOf s.drops name wear

private theorem collect_conserves (w : World) (p : Physics.Body) (s : Session) (name : String) (wear : Nat) :
    looseAndPacked (collect w p s) name wear = looseAndPacked s name wear := by
  let r := Drops.tickReport w p s.drops s Workbench.pickup
  have eq : Workbench.items (collect w p s) = Workbench.items r.bag :=
    Workbench.items_fields _ _ rfl rfl rfl rfl rfl
  unfold looseAndPacked
  rw [eq]
  exact Workbench.pickup_conserves_world w p s.drops s name wear

private theorem holdings_eq (s t : Session) (name : String) (wear : Nat)
    (inventory : s.game.inventory = t.game.inventory) (crafting : s.crafting = t.crafting)
    (apples : s.apples = t.apples) (wood : s.pickWear = t.pickWear) (stone : s.stoneWear = t.stoneWear)
    (drops : s.drops = t.drops) : looseAndPacked s name wear = looseAndPacked t name wear := by
  unfold looseAndPacked
  rw [Workbench.items_fields s t inventory crafting apples wood stone, drops]

theorem tick_items_conserved (s : Session) (i : Physics.Input) (name : String) (wear : Nat) :
    looseAndPacked (tick s i) name wear = looseAndPacked s name wear +
      (if s.health > 0 && (tick s i).health == 0 then
        Slots.stock (DeathDrops.reserved (Workbench.layout s) ++ armourAfter s i) name wear else 0) := by
  unfold tick
  split
  · rename_i dead
    simp [beq_iff_eq.mp dead]
  · rename_i alive
    have hp : s.health > 0 := by simpa [Nat.pos_iff_ne_zero] using alive
    dsimp only
    split
    · rename_i fatal
      simp only [looseAndPacked,DeathDrops.released_empty]
      simp [DeathDrops.release,DeathDrops.emit_identity,DeathDrops.ownedWith,Slots.stock,Slots.blank,
        Slots.quantity,Workbench.items,armourAfter,hp,Nat.add_comm,Nat.add_assoc]
      intro notFatal
      exact False.elim (notFatal (beq_iff_eq.mp fatal))
    · rename_i live
      split
      · simp only [live,Bool.and_false]
        apply holdings_eq <;> rfl
      · rw [collect_conserves]
        simp only [collect,withBag,live,Bool.and_false]
        apply holdings_eq <;> rfl

private theorem minedItem_nonempty (p : Pos) (b : Block) (sheared : Bool) (n : Nat) : (minedItem p b sheared n).isEmpty = false := by
  cases b <;> try rfl
  case flora f => cases f <;> rfl
  all_goals simp only [minedItem]; split <;> rfl

private theorem edit_mine_drops (s : Session) (p : Pos)
    (changed : (edit s (.mine p)).game.mined ≠ s.game.mined) :
    (edit s (.mine p)).drops = (ChestSpill.observe s.chestState s.game (.mine p)).drops := by
  unfold edit at *
  dsimp only at *
  split
  · rfl
  · rename_i fail
    simp [fail] at changed

private theorem dig_drop_entities (s : Session) (p : Pos) (success : (dig s p).game.mined ≠ s.game.mined) :
    (dig s p).drops = Drops.spawn (ChestSpill.observe s.chestState s.game (.mine p)).drops p
      (minedItem p (s.game.world.get p) (shearsSurvive (Workbench.hotbarStack s)) s.game.mined)
      (harvestYield s p (s.game.world.get p)) := by
  by_cases dead : s.health == 0
  · simp [dig, dead] at success
  by_cases far : !inReach s p
  · simp [dig, dead, far] at success
  by_cases blocked : (digStrength s (s.game.world.get p)).isNone
  · simp [dig, dead, far, blocked] at success
  by_cases same : (edit s (.mine p)).game.mined == s.game.mined
  · simp [dig, dead, far, blocked, beq_iff_eq.mp same] at success
  have changed : (edit s (.mine p)).game.mined ≠ s.game.mined := by simpa using same
  have result : (dig s p).drops = Drops.spawn (edit s (.mine p)).drops p (minedItem p (s.game.world.get p) (shearsSurvive (Workbench.hotbarStack s)) s.game.mined) (harvestYield s p (s.game.world.get p)) := by
    simp [dig,dead,far,blocked,same]
  rw [result, edit_mine_drops s p changed]

theorem dig_leaf_drops (s : Session) (p : Pos) (success : (dig s p).game.mined ≠ s.game.mined)
    (leaf : s.game.world.get p = .leaves) :
    (dig s p).drops =
      (if shearsSurvive (Workbench.hotbarStack s) then Drops.spawn s.drops p "default:leaves" 1
       else if leafRoll s p == 0 then Drops.spawn s.drops p "default:sapling" 1 else s.drops) := by
  rw [dig_drop_entities s p success, leaf]
  cases sheared : shearsSurvive (Workbench.hotbarStack s) <;> cases lucky : leafRoll s p == 0 <;>
    simp [ChestSpill.observe,Session.chestState,leaf,minedItem,nodeName,harvestYield,
      Tools.harvests,leafCount,sheared,lucky,Drops.spawn,Block.isLeaves]

theorem dig_creates_yield (s : Session) (p : Pos) (success : (dig s p).game.mined ≠ s.game.mined) :
    Drops.quantity (dig s p).drops = Drops.quantity s.drops +
      (if s.game.world.get p == .chest || s.game.world.get p == .dispenser then ChestSpill.count (Chests.get s.chests p)
       else if s.game.world.get p == .furnace then ChestSpill.count (Furnaces.get s.furnaces p).cells else 0) + harvestYield s p (s.game.world.get p) := by
  rw [dig_drop_entities s p success,Drops.spawn_quantity _ _ _ _ (minedItem_nonempty _ _ _ _)]
  by_cases chest : s.game.world.get p == .chest <;> by_cases dispenser : s.game.world.get p == .dispenser <;> by_cases furnace : s.game.world.get p == .furnace <;>
    simp [ChestSpill.observe,chest,dispenser,furnace,Session.chestState,ChestSpill.spill_count]

theorem dig_lapis_drops (s : Session) (p : Pos) (success : (dig s p).game.mined ≠ s.game.mined)
    (ore : s.game.world.get p = .lapisOre) :
    (dig s p).drops = Drops.spawn s.drops p "overworld:lapis_lazuli" (harvestYield s p .lapisOre) ∧
    (if Tools.harvests (Workbench.hotbarStack s).name .lapisOre then
      4 ≤ harvestYield s p .lapisOre ∧ harvestYield s p .lapisOre ≤ 8
     else harvestYield s p .lapisOre = 0) := by
  constructor
  · rw [dig_drop_entities s p success,ore]
    simp [ChestSpill.observe, Session.chestState, ore, minedItem]
  · simp only [harvestYield,minedCount]
    split <;> simp [FarmRules.roll,Block.isSpawner,Block.isLeaves] <;> omega

theorem dig_no_yield_of_wrong_tool (s : Session) (p : Pos)
    (success : (dig s p).game.mined ≠ s.game.mined)
    (wrong : Tools.harvests (Workbench.hotbarStack s).name (s.game.world.get p) = false)
    (chest : s.game.world.get p ≠ .chest) (dispenser : s.game.world.get p ≠ .dispenser) (furnace : s.game.world.get p ≠ .furnace) :
    Drops.quantity (dig s p).drops = Drops.quantity s.drops := by
  simpa [harvestYield,wrong,chest,dispenser,furnace] using dig_creates_yield s p success

theorem dead_tick (s : Session) (dead : s.health = 0) (i : Physics.Input) : tick s i = s := by
  simp [tick, dead]

theorem tick_world (s : Session) (i : Physics.Input) : (tick s i).game.world = s.game.world := by
  unfold tick
  split
  · rfl
  · dsimp only
    split <;> first | rfl | split <;> rfl

theorem tick_health (s : Session) (i : Physics.Input) : (tick s i).health ≤ s.health := by
  unfold tick
  split
  · exact Nat.le_refl _
  · dsimp only
    split <;> first | exact Nat.sub_le _ _ | split <;> exact Nat.sub_le _ _

theorem tick_clear (s : Session) (i : Physics.Input)
    (clear : Physics.canOccupy s.game.world (body s) = true) :
    Physics.canOccupy (tick s i).game.world (body (tick s i)) = true := by
  unfold tick
  split
  · exact clear
  · dsimp only
    split
    · exact Creatures.encounter_clear _ _ _ _ _ _ _ (travel_clear s i clear) (Rails.carrying s.carts .walker)
    · split <;> exact Creatures.encounter_clear _ _ _ _ _ _ _ (travel_clear s i clear) (Rails.carrying s.carts .walker)

end Voxel.Survival
