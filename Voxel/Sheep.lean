import Voxel.Cows

namespace Voxel.Sheep
open Physics

abbrev height := Grazers.cowHeight
abbrev radius := Grazers.radius
def wool := nodeName .wool
abbrev hit := Grazers.hit height

def woolly (a : Grazers.Animal) : Bool := a.yieldCount.val == 1

private def overlaps (b other : Body) (r h : Int) : Bool :=
  (b.x-other.x).natAbs < (radius+r).toNat && (b.z-other.z).natAbs < (radius+r).toNat &&
    b.y < other.y+h && other.y < b.y+height

private def blockedByMob (s : Session) (b : Body) :=
  s.pigs.pig.any (fun p => overlaps b p.body Pigs.radius Pigs.height) ||
    s.cows.animal.any (fun c => overlaps b c.body Cows.radius Cows.height) ||
    s.creatures.mob.any (fun m => overlaps b m.body Physics.radius Physics.height)

def spawn (s : Session) (world : World) (time : Nat) (player : Body) (serial : Nat) : Option Grazers.Animal := do
  let a ← Cows.spawn s world (time+7919) player (serial+4)
  guard (!blockedByMob s a.body)
  return {a with yieldCount := ⟨1,by decide⟩}

def tick (old s : Session) : Session :=
  if s.health == 0 || Rails.carrying s.carts .sheep then s else
  let player := Survival.body s
  let (pa,flock) := Grazers.encounter height (spawn s) s.game.world s.worldTime (Survival.body old) player s.sheep (Cows.lightAt s)
  let accept := !s.ridingBoat.isSome && !s.ridingCart.isSome && !s.creatures.mob.any (fun m => Contact.overlap pa m.body) &&
    !s.pigs.pig.any (fun p => Pigs.touches pa p.body) && !s.cows.animal.any (fun c => Grazers.touches Cows.height pa c.body)
  let actual := if accept then pa else player
  let crowded := fun b => blockedByMob s b || Grazers.touches height actual b
  let next := flock.animal.bind fun a =>
    if !(crowded a.body) then some a else do
      let prev ← s.sheep.animal
      guard (!(crowded prev.body) && Grazers.clear height s.game.world prev.body)
      return {a with body := prev.body}
  {s with sheep := {flock with animal := next}, body := some actual,
          player := if canStand s.game.world actual.cell then actual.cell else s.player}

theorem tick_safe (old s : Session) (valid : s.WellFormed) : (tick old s).WellFormed := by
  have standing (p : Pos) : canStand s.game.world (if canStand s.game.world p then p else s.player) = true := by
    split <;> first | assumption | exact valid.standing
  unfold tick
  split
  · exact valid
  · exact ⟨valid.addressed,standing _,valid.slotValid,valid.aimMin,valid.aimMax⟩

def punch (s : Session) (yaw pitch : Int) : Session := Id.run do
  if s.health == 0 then return s
  let some sheep := s.sheep.animal | return s
  let name := (Workbench.hotbarStack s).name
  let r := Grazers.punch height s.game.world (Survival.body s) yaw pitch (Tools.melee name) s.sheep
  if !r.landed then return s
  let next := Workbench.wearPick s (Tools.combatWear name)
  let poses := if r.state.animal.isNone then s.deathPoses.push (DeathPose.start .sheep sheep.body sheep.yaw) else s.deathPoses
  return {next with sheep := r.state, deathPoses := poses, drops := Drops.spawn s.drops sheep.body.cell wool r.yield}

def shearYield (time x z : Nat) : Nat := 1 + Grazers.randomWord (time+31*x+17*z) % 3

def shear (s : Session) (yaw pitch : Int) : Option Session := do
  guard (s.health > 0 && (Workbench.hotbarStack s).name == "overworld:shears")
  let a ← s.sheep.animal
  guard (woolly a)
  let _ ← hit s.game.world (Survival.body s).eye yaw pitch a
  let n := shearYield s.worldTime a.body.x.natAbs a.body.z.natAbs
  let worn := Workbench.wearPick s 1
  return {worn with sheep := {s.sheep with animal := some {a with yieldCount := ⟨0,by decide⟩}},
                    drops := Drops.spawn s.drops a.body.cell wool n, message := "Sheared sheep."}

theorem shearYield_range (time x z : Nat) : 1 ≤ shearYield time x z ∧ shearYield time x z ≤ 3 := by
  unfold shearYield; have := Nat.mod_lt (Grazers.randomWord (time+31*x+17*z)) (by decide : 0 < 3); omega

end Voxel.Sheep
