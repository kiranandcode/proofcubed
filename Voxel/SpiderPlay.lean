import Voxel.Cows

namespace Voxel.SpiderPlay
open Physics

def stringItem := "overworld:string"

private def spawn (s : Session) : Option Spider.Mob := do
  guard (s.worldTime%150 == 0 && !s.game.world.generator.isNether)
  let offsets : Array (Int × Int) := #[(0,25),(-25,0),(18,-18),(-18,18),(25,0),(-18,-18),(0,-25),(18,18)]
  let (dx,dz) := offsets[s.worldTime/150%8]!
  let player := (Survival.body s).cell
  let w := s.game.world
  for dy in [0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6,7,-7,8,-8] do
    let p := ⟨player.x+dx,player.y+dy,player.z+dz⟩
    let b := Physics.spawn p
    if w.get p != .air || (w.get {p with y := p.y-1}).passable || !Spider.clear w b then continue
    if (p.x-s.spawnPoint.x)^2+(p.y-s.spawnPoint.y)^2+(p.z-s.spawnPoint.z)^2 < 24^2 then continue
    if Cows.lightAt s p > 7 then continue
    let seed := (hash (s.worldTime,p.x,p.y,p.z)).toNat
    return {body := b, dark := true, yaw := (seed%8)*45, loot := seed/16%3}
  none

private def bite (s : Session) (mob : Spider.Mob) (p : Body) : Session :=
  let protection := Armour.hit s.armour s.armourCarry 2
  let hp := s.health-protection.damage
  let knocked := Contact.knock p mob.body mob.yaw
  let next := {s with
    spider := some {mob with cooldown := 50}, body := some knocked, health := hp
    armour := protection.cells, armourCarry := protection.carry, hurtTicks := 15
    hurtCamera := LivingImpact.Camera.start p s.yaw (some mob.body) s.worldTime
    ridingCart := none, ridingBoat := none, deaths := if hp == 0 then s.deaths+1 else s.deaths
    message := if hp == 0 then "You died." else "Spider bite."}
  if hp == 0 then DeathDrops.release s next knocked else next

private theorem bite_safe (s : Session) (m : Spider.Mob) (p : Body) (h : s.WellFormed) :
    (bite s m p).WellFormed := by
  unfold bite
  dsimp only
  split <;> exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

private def separate (w : World) (p : Body) (m : Spider.Mob) : Spider.Mob :=
  if !Spider.touches p m.body then m else
    let x := m.body.x-p.x
    let z := m.body.z-p.z
    let push := fun (d : Int) => (if d < 0 then -1 else 1)*(1000-(d.natAbs : Int))
    let b := if x.natAbs ≥ z.natAbs then Spider.slide w m.body .x (push x) else Spider.slide w m.body .z (push z)
    {m with body := b}

private def advance (s : Session) (prior : Spider.Mob) (p : Body) : Spider.Mob :=
  let m := if s.worldTime%25 == 0 then {prior with dark := Cows.lightAt s prior.body.cell < 12} else prior
  Spider.move s.game.world m p s.worldTime

def tick (s : Session) (seated := Rails.carrying s.carts .spider) : Session := Id.run do
  if s.health == 0 || seated then return s
  let some prior := s.spider | return {s with spider := spawn s}
  let p := Survival.body s
  if (p.x-prior.body.x)^2+(p.z-prior.body.z)^2 > 128000^2 then return {s with spider := none}
  let next := advance s prior p
  let close := (p.x-next.body.x)^2+(p.z-next.body.z)^2 < 2000^2 && next.body.y < p.y+Physics.height && p.y < next.body.y+Spider.height
  let separated := separate s.game.world p next
  if next.hostile && next.cooldown == 0 && s.hurtTicks == 0 && close &&
      Sight.clear s.game.world (next.body.x,next.body.y+450,next.body.z) p.eye then
    return bite s separated p
  return {s with spider := some separated}

theorem tick_safe (s : Session) (h : s.WellFormed) : (tick s).WellFormed := by
  simp only [tick,Id.run,pure]
  split
  · exact h
  split
  · split
    · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
    · split <;> first | exact bite_safe _ _ _ h | exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
  · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

def damage (s : Session) (force : Nat) (dx dz : Int) : Session := Id.run do
  let some m := s.spider | return s
  if m.hurt > 0 || force == 0 then return s
  if force ≥ m.health then
    return {s with
      spider := none, drops := Drops.spawn s.drops m.body.cell stringItem m.loot
      deathPoses := s.deathPoses.push (DeathPose.start .spider m.body m.yaw)}
  let source := {m.body with x := m.body.x-dx,z := m.body.z-dz}
  return {s with spider := some {m with
    health := m.health-force, hurt := 25, hostile := true, body := Contact.knock m.body source m.yaw}}

theorem damage_safe (s : Session) (force : Nat) (dx dz : Int) (h : s.WellFormed) :
    (damage s force dx dz).WellFormed := by
  simp only [damage,Id.run,pure]
  split <;> repeat' split
  all_goals first | exact h | exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

theorem absent_no_loot (s : Session) (n : Nat) (x z : Int) (absent : s.spider = none) :
    damage s n x z = s := by simp [damage,absent]

theorem lethal_loot (s : Session) (m : Spider.Mob) (n : Nat) (x z : Int)
    (target : s.spider = some m) (ready : m.hurt = 0) (force : n ≠ 0) (lethal : m.health ≤ n) :
    (damage s n x z).spider = none ∧
    Drops.quantity (damage s n x z).drops = Drops.quantity s.drops+m.loot := by
  simpa [damage,target,ready,force,lethal] using
    (Drops.spawn_quantity s.drops m.body.cell stringItem m.loot (by decide))

def punch (s : Session) (yaw pitch : Int) : Session := Id.run do
  let some m := s.spider | return s
  let p := Survival.body s
  if s.health == 0 || m.hurt > 0 || (Spider.hit s.game.world p.eye yaw pitch m).isNone then return s
  let weapon := (Workbench.hotbarStack s).name
  return damage (Workbench.wearPick s (Tools.combatWear weapon)) (Tools.playerMelee weapon (Survival.body s).vy) (m.body.x-p.x) (m.body.z-p.z)

end Voxel.SpiderPlay
