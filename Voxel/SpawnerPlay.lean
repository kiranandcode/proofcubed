import Voxel.Ranged

namespace Voxel.SpawnerPlay
open DungeonActors

private def pos (b : Physics.Body) : Pos := ⟨b.x,b.y,b.z⟩

private def occupants (s : Session) : Array Mob := Id.run do
  let mut all := s.residents.map (·.mob)
  if let some w := s.creatures.mob then all := all.push (.walker w)
  if let some k := s.ranged.skeleton then all := all.push (.skeleton k)
  if let some a := s.spider then all := all.push (.spider a)
  return all

private def overlaps (p : Pos) (r h : Int) (other : Physics.Body) (r₂ h₂ : Int) : Bool :=
  Spawner.intersects p r h ⟨other.x-r₂,other.y,other.z-r₂⟩ ⟨other.x+r₂,other.y+h₂,other.z+r₂⟩

private def clear (s : Session) (all : Array Mob) (born : List Spawner.Site) (kind : Block) (p : Pos) : Bool := Id.run do
  let (r,h) := dimensions kind
  if overlaps p r h (Survival.body s) Physics.radius Physics.height ||
      s.pigs.pig.any (fun a => overlaps p r h a.body Pigs.radius Pigs.height) ||
      s.cows.animal.any (fun a => overlaps p r h a.body Cows.radius Cows.height) ||
      s.sheep.animal.any (fun a => overlaps p r h a.body Grazers.radius Grazers.cowHeight) then return false
  if all.any (fun m => let d := dimensions m.kind; overlaps p r h m.body d.1 d.2) then return false
  if born.any (fun site => let b := site.feet; Spawner.intersects p r h ⟨b.x-r,b.y,b.z-r⟩ ⟨b.x+r,b.y+h,b.z+r⟩) then return false
  for ix in [:(((p.x+r-1)/1000-(p.x-r)/1000+1).toNat)] do
    for iy in [:(((p.y+h-1)/1000-p.y/1000+1).toNat)] do
      for iz in [:(((p.z+r-1)/1000-(p.z-r)/1000+1).toNat)] do
        if s.game.world.get ⟨(p.x-r)/1000+ix,p.y/1000+iy,(p.z-r)/1000+iz⟩ != .air then return false
  return true

private def prepareLight (s : Session) (center : Pos) : Session × ByteArray := Id.run do
  let anchor := Geometry.sceneAnchor center
  if let some (p,ground,water,data) := s.cageLight then
    if p == anchor && s.groundRevision == ground && s.waterRevision == water then return (s,data)
  let data := TorchLight.volume s.game.world anchor s.torches
  return ({s with cageLight := some (anchor,s.groundRevision,s.waterRevision,data)},data)

private def spawnCages (s : Session) : Session := Id.run do
  let player := Survival.body s
  let (x,y,z) := player.eye
  let eye : Pos := ⟨x,y,z⟩
  let mut next := s
  let mut clocks := #[]
  for c in s.cages do
    let kind := s.game.world.get c.pos
    unless kind.isSpawner do continue
    if !Spawner.active c.pos eye then
      clocks := clocks.push c
      continue
    let all := occupants next
    let (r,h) := dimensions kind
    let nearby := all.foldl (fun n m => n + (m.kind == kind && Spawner.inCensus c.pos (pos m.body) r h).toNat) 0
    let (cached,data) := if c.delay == 0 && nearby < 6 then prepareLight next c.pos else (next,ByteArray.empty)
    next := cached
    let anchor := Geometry.sceneAnchor c.pos
    let accept := fun (i : Nat) (born : List Spawner.Site) (site : Spawner.Site) => Id.run do
      if !clear next all born kind site.feet then return false
      let p := site.feet
      let idx := TorchLight.fieldIndex (p.x/1000-anchor.x+32).toNat (p.y/1000-anchor.y+16).toNat (p.z/1000-anchor.z+32).toNat
      let packed := data[idx]!.toNat
      let sky := packed/16
      let light := Daylight.effective sky (packed%16) (Daylight.skySubtraction s.worldTime)

      return Spawner.lightAllows sky light (JavaRandom.seed (hash (c.rng,i,p.x,p.z)).toNat)
    let (result,rng) := Spawner.tick c.pos eye c.delay nearby accept c.rng
    clocks := clocks.push {c with delay := result.delay,rng}
    let births := result.births.map (fun site => Mob.fromSite kind site rng)
    for m in births do
      next := {next with residents := next.residents.push ⟨next.residentSerial,m⟩,residentSerial := next.residentSerial+1}
  return {next with cages := clocks}

private def walker (s : Session) : Session := Id.run do
  let some m := s.creatures.mob | return s
  let b := Survival.body s
  let step := Creatures.active s.game.world s.worldTime b m s.creatures
  let some moved := step.state.mob | return {s with creatures := step.state}
  let (player,separated) := Contact.resolve s.game.world b m.body b moved.body
  let after := {s with body := some player,creatures := {step.state with mob := separated.map fun body => {moved with body}}}
  if step.damage == 0 || s.hurtTicks > 0 then return after
  let protection := Armour.hit s.armour s.armourCarry step.damage
  let hp := s.health-protection.damage
  let knocked := Contact.knock player moved.body moved.yaw
  let hurt := {after with
    health := hp,body := some knocked,armour := protection.cells,armourCarry := protection.carry,
    hurtCamera := LivingImpact.Camera.start player s.yaw (some moved.body) s.worldTime
    hurtTicks := 15, deaths := s.deaths+(if hp == 0 then 1 else 0),message := if hp == 0 then "You died." else "Zombie attack."}
  return if hp == 0 then DeathDrops.release s hurt knocked else hurt

private def advance (s : Session) : Session := Id.run do
  let edge := s.worldTime%5 == 0 || s.worldTime%5 == 3
  let mut state := s

  for j in [:s.residents.size] do
    if state.health == 0 then break
    let i := s.residents.size-1-j
    let prior := state.residents[i]!
    let tag := prior.id
    if Rails.carrying state.carts (.resident tag) then continue
    state := state.withResident i walker (if edge then (fun n => Ranged.encounter n (.resident tag)) else id) (fun n => SpiderPlay.tick n false)
    if let some moved := state.residents[i]? then
      if moved.id == tag then
        let others := state.residents.filter (·.id != tag)
        let touching := fun (b : Physics.Body) => others.any fun other =>
          let a := dimensions moved.mob.kind
          let d := dimensions other.mob.kind
          overlaps (pos b) a.1 a.2 other.mob.body d.1 d.2
        if touching moved.mob.body && !touching prior.mob.body then
          state := {state with residents := state.residents.set! i {moved with mob := moved.mob.setBody prior.mob.body}}
  if edge && state.health > 0 then return spawnCages state
  return state

def tick (s : Session) : Session :=
  if s.health == 0 || (s.cages.isEmpty && s.residents.isEmpty) then s else
    let n := advance s
    {s with
      residentSerial := n.residentSerial,cages := n.cages,cageLight := n.cageLight,residents := n.residents,ranged := n.ranged,body := n.body,
      health := n.health,armour := n.armour,armourCarry := n.armourCarry,hurtTicks := n.hurtTicks,hurtCamera := n.hurtCamera,deaths := n.deaths,
      drops := n.drops,deathPoses := n.deathPoses,earned := n.earned,defeatedWalkers := n.defeatedWalkers,
      game := {s.game with inventory := n.game.inventory},crafting := n.crafting,apples := n.apples,pickWear := n.pickWear,
      stoneWear := n.stoneWear,ridingCart := n.ridingCart,ridingBoat := n.ridingBoat,openChest := n.openChest, chestOwners := n.chestOwners,
      openFurnace := n.openFurnace,openBench := n.openBench,message := n.message}

theorem tick_safe (s : Session) (h : s.WellFormed) : (tick s).WellFormed := by
  unfold tick
  split <;> exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

end Voxel.SpawnerPlay
