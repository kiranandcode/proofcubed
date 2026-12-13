import Voxel.SpiderPlay
import Voxel.Sheep

namespace Voxel.Ranged
open Arrows

def bow := "overworld:bow"
def ammunition := "overworld:arrow"
def feather := "overworld:feather"

def shoot (s : Session) (yaw pitch : Int) : Session := Id.run do
  if s.health == 0 || (Workbench.hotbarStack s).name != bow then return s
  let some bag := Workbench.spendOne s ammunition | return {s with message := "No arrows."}
  let r := s.ranged
  return {bag with ranged := {r with arrows := r.arrows.push (launch (Survival.body s) yaw pitch r.serial), serial := r.serial+1},
                   message := "Fired arrow."}

theorem shoot_commits (s bag : Session) (yaw pitch : Int) (alive : s.health ≠ 0)
    (equipped : (Workbench.hotbarStack s).name = bow)
    (paid : Workbench.spendOne s ammunition = some bag) :
    (shoot s yaw pitch).ranged.arrows = s.ranged.arrows.push (launch (Survival.body s) yaw pitch s.ranged.serial) ∧
    (shoot s yaw pitch).ranged.serial = s.ranged.serial+1 ∧ (shoot s yaw pitch).crafting = bag.crafting := by
  simp [shoot, alive, equipped, paid]

theorem empty_quiver (s : Session) (yaw pitch : Int)
    (empty : Workbench.spendOne s ammunition = none) : (shoot s yaw pitch).ranged = s.ranged := by
  by_cases dead : s.health = 0 <;> by_cases equipped : (Workbench.hotbarStack s).name = bow <;>
    simp [shoot, dead, equipped, empty]

def targets (s : Session) : Array Target := Id.run do
  let mut ts := #[]
  if s.health > 0 then ts := ts.push (target .player (Survival.body s) Physics.radius Physics.height)
  if let some k := s.ranged.skeleton then ts := ts.push (target .skeleton k.body Physics.radius Physics.height)
  if let some m := s.creatures.mob then ts := ts.push (target .walker m.body Physics.radius Physics.height)
  if let some spider := s.spider then ts := ts.push (target .spider spider.body Spider.radius Spider.height)
  if let some p := s.pigs.pig then ts := ts.push (target .pig p.body Pigs.radius Pigs.height)
  if let some c := s.cows.animal then ts := ts.push (target .cow c.body Cows.radius Cows.height)
  if let some c := s.sheep.animal then ts := ts.push (target .sheep c.body Sheep.radius Sheep.height)
  for i in [:s.residents.size] do
    let entry := s.residents[i]!
    let m := entry.mob
    let (r,h) := DungeonActors.dimensions m.kind
    ts := ts.push (target (.resident entry.id) m.body r h)
  return ts

def aimed (s : Session) (yaw pitch : Int) : Option Rat := do
  let k ← s.ranged.skeleton
  let b := k.body
  Sight.hitBox s.game.world (Survival.body s).eye yaw pitch 3000 (b.x-300,b.y,b.z-300) (b.x+300,b.y+1800,b.z+300)

private def hurtSkeleton (s : Session) (n : Nat) (credit : Bool) : Session :=
  match s.ranged.skeleton with
  | none => s
  | some k =>
    if k.hurt > 0 then s else if k.health > n then
      {s with ranged := {s.ranged with skeleton := some {k with health := k.health-n,hurt := 10}}}
    else
      {s with
        ranged := {s.ranged with skeleton := none, spawnWait := 360}
        deathPoses := s.deathPoses.push (DeathPose.start .skeleton k.body k.yaw)
        drops := Drops.spawn s.drops k.body.cell ammunition ((hash (s.worldTime,k.body.x)).toNat%3)
        earned := if credit then Milestones.record s.earned .killMonster else s.earned}

def punch (s : Session) (yaw pitch : Int) : Session :=
  let weapon := (Workbench.hotbarStack s).name
  if s.health > 0 && (aimed s yaw pitch).isSome && s.ranged.skeleton.any (·.hurt == 0) then
    hurtSkeleton (Workbench.wearPick s (Tools.combatWear weapon)) (Tools.playerMelee weapon (Survival.body s).vy) true
  else s

private def shooterBody (s : Session) : Owner → Option Physics.Body
  | .player => some (Survival.body s)
  | .skeleton => s.ranged.skeleton.map (·.body)
  | .resident id => (s.residents.find? (·.id == id)).map (·.mob.body)

private def hurtPlayer (s : Session) (source : Option Physics.Body) : Session :=
  let hit := Armour.hit s.armour s.armourCarry damage
  let hp := s.health-hit.damage
  let next := {s with
    health := hp, armour := hit.cells, armourCarry := hit.carry, hurtTicks := 15,
    hurtCamera := LivingImpact.Camera.start (Survival.body s) s.yaw source s.worldTime
    message := if hp == 0 then "You died. Press R to respawn." else "Hit by an arrow."}
  if hp == 0 then DeathDrops.release s {next with deaths := s.deaths+1,ridingBoat := none} (Survival.body s) else next

private def hurtWalker (s : Session) (credit : Bool) : Session :=
  match s.creatures.mob with
  | none => s
  | some m => if m.hurtTicks > 0 then s else if m.health > damage then
      {s with creatures := {s.creatures with mob := some {m with health := m.health-damage,hurtTicks := 20}}}
    else {s with
      creatures := {s.creatures with mob := none}, defeatedWalkers := s.defeatedWalkers + (if credit then 1 else 0)
      deathPoses := s.deathPoses.push (DeathPose.start .walker m.body m.yaw)
      drops := Drops.spawn s.drops m.body.cell feather ((hash (s.worldTime,m.body.x)).toNat%3)
      earned := if credit then Milestones.record s.earned .killMonster else s.earned}

private def hitGrazer (s : Session) (a : Arrow) (herd : Grazers.State)
    (write : Session → Grazers.State → Session) (kind : DeathPose.Kind) (loot : String) : Session := Id.run do
  let some animal := herd.animal | return s
  let hit := Grazers.damageAt herd damage (shooterBody s a.owner)
  if !hit.landed then

    let v := a.velocity
    let bounced := {a with velocity := ⟨(-v.x).tdiv 10,(-v.y).tdiv 10,(-v.z).tdiv 10⟩,age := 0}
    let moved := Arrows.fly bounced ((s.game.world.get ⟨a.pos.x/1000,a.pos.y/1000,a.pos.z/1000⟩).isWater)
    return {s with ranged := {s.ranged with arrows := s.ranged.arrows.push {moved with age := 0}}}
  let s := write s hit.state
  if hit.state.animal.isSome then return s
  return {s with
    drops := Drops.spawn s.drops animal.body.cell loot hit.yield,
    deathPoses := s.deathPoses.push (DeathPose.start kind animal.body animal.yaw)}

private def hit (s : Session) (a : Arrow) : Victim → Session
  | .resident id => match s.residents.findIdx? (·.id == id) with
    | none => s
    | some i => s.withResident i (fun n => hurtWalker n (a.owner == .player))
        (fun n => hurtSkeleton n damage (a.owner == .player)) (fun n => SpiderPlay.damage n damage a.velocity.x a.velocity.z)
  | .player => hurtPlayer s (shooterBody s a.owner)
  | .spider => SpiderPlay.damage s damage a.velocity.x a.velocity.z
  | .skeleton => hurtSkeleton s damage (a.owner == .player)
  | .walker => hurtWalker s (a.owner == .player)
  | .pig => hitGrazer s a s.pigs.herd (fun n h => {n with pigs := Pigs.fromHerd h}) .pig Pigs.raw
  | .cow => hitGrazer s a s.cows (fun n h => {n with cows := h}) .cow Cows.leather
  | .sheep => hitGrazer s a s.sheep (fun n h => {n with sheep := h}) .sheep Sheep.wool

private def spawn (s : Session) : Option Skeleton := do
  guard (!s.game.world.generator.isNether && Creatures.night s.worldTime)
  let p := (Survival.body s).cell
  let (dx,dz) := (#[(0,10),(9,7),(-10,0),(-7,-8),(0,-10),(8,-7),(-8,7),(10,0)] : Array (Int × Int))[s.ranged.serial%8]!
  let x := p.x+dx; let z := p.z+dz
  ([0,1,-1,2,-2,3,-3,4,-4] : List Int).findSome? fun dy =>
    let cell : Pos := ⟨x,p.y+dy,z⟩
    if canStand s.game.world cell && !s.torches.any (fun t =>
       (t.cell.x-x).natAbs+(t.cell.z-z).natAbs+(t.cell.y-cell.y).natAbs < 8) then
      some {body := Physics.spawn cell}
    else none

def encounter (s : Session) (shooter : Owner := .skeleton) : Session := Id.run do
  let r := s.ranged
  let some k := r.skeleton | do
    if r.spawnWait > 0 then return {s with ranged := {r with spawnWait := r.spawnWait-1}}
    return {s with ranged := {r with skeleton := spawn s, spawnWait := 160, serial := r.serial+1}}
  if shooter == .skeleton && Rails.carrying s.carts .skeleton then return s
  let player := Survival.body s
  let dx := player.x-k.body.x; let dz := player.z-k.body.z
  let dist := (dx.toInt64.toFloat*dx.toInt64.toFloat+dz.toInt64.toFloat*dz.toInt64.toFloat).sqrt
  if dist > 128000 then return {s with ranged := {r with skeleton := none,spawnWait := 100}}
  let yaw := (Float.atan2 (-dx.toInt64.toFloat) dz.toInt64.toFloat * 57.295779513).round.toInt64.toInt
  let body := (Physics.step s.game.world k.body {yaw,forward := if dist > 8500 then 1 else 0}).body
  let next := {k with body,yaw,cooldown := k.cooldown-1,hurt := k.hurt-1}
  let (sx,sy,sz) := body.eye
  let (tx,ty,tz) := player.eye
  let canFire := dist < 10000 && k.cooldown == 0 && Sight.clear s.game.world (sx,sy,sz) (tx,ty,tz)
  let s := if canFire then
    let delta := (⟨tx-sx,ty-300-sy+(dist*0.2).round.toInt64.toInt,tz-sz⟩ : Pos)
    let a : Arrow := ⟨shooter,⟨sx,sy-100,sz⟩,trajectory delta 600 12 r.serial,0,none,0⟩
    {s with ranged := {r with skeleton := some {next with cooldown := 29},arrows := r.arrows.push a,serial := r.serial+1}}
    else {s with ranged := {r with skeleton := some next}}
  if !s.game.world.generator.isNether && Daylight.ratio (Daylight.luantiTime s.worldTime) > 800 && s.worldTime%50 == 0 &&
      Ground.openSky s.game.world body.cell (· != .air) then return hurtSkeleton s 1 false
  return s

private def advance (s : Session) : Session := Id.run do
  let mut next := encounter s
  let arrows := next.ranged.arrows
  next := {next with ranged := {next.ranged with arrows := #[]}}
  for a in arrows do
    let b := Survival.body next
    if next.health > 0 && a.owner == .player && a.embedded.isSome && a.groundTicks ≥ 6 &&
        (a.pos.x-b.x).natAbs < 1000 && (a.pos.z-b.z).natAbs < 1000 &&
        b.y-300 ≤ a.pos.y && a.pos.y ≤ b.y+2000 then
      let (bag,n) := Workbench.pickup next (Crafting.Stack.of ammunition 1)
      if n == 1 then
        next := {bag with pickups := next.pickups+1}
        continue
    match Arrows.step next.game.world (targets next) a with
    | .moving v => next := {next with ranged := {next.ranged with arrows := next.ranged.arrows.push v}}
    | .gone => pure ()
    | .hit victim => next := hit next a victim
  return next

def tick (s : Session) : Session :=
  if s.health == 0 || !(s.worldTime%5 == 0 || s.worldTime%5 == 3) then s else
    let n := advance s
    {s with residents := n.residents, ranged := n.ranged, spider := n.spider, creatures := n.creatures, cows := n.cows, sheep := n.sheep, pigs := n.pigs,
            health := n.health, deaths := n.deaths, armour := n.armour, armourCarry := n.armourCarry,
            drops := n.drops, deathPoses := n.deathPoses, pickups := n.pickups, hurtTicks := n.hurtTicks, hurtCamera := n.hurtCamera,
            game := {s.game with inventory := n.game.inventory}, crafting := n.crafting, earned := n.earned,
            apples := n.apples, pickWear := n.pickWear, stoneWear := n.stoneWear, defeatedWalkers := n.defeatedWalkers,
            ridingBoat := n.ridingBoat, ridingCart := n.ridingCart, openBench := n.openBench, openChest := n.openChest, chestOwners := n.chestOwners,
            openFurnace := n.openFurnace, message := n.message}

theorem tick_safe (s : Session) (h : s.WellFormed) : (tick s).WellFormed := by
  unfold tick
  split <;> exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

end Voxel.Ranged
