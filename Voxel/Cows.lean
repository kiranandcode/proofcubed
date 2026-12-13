import Voxel.Crops
import Voxel.Survival
import Voxel.Buckets

namespace Voxel.Cows
open Physics

abbrev height := Grazers.cowHeight
abbrev radius := Grazers.radius
def leather := "mobs:leather"
abbrev milkBucket := Buckets.milk
abbrev hit := Grazers.hit height

def spawnRule (grass : Bool) (light : Nat) (clear dry free : Bool) : Bool :=
  grass && light > 8 && clear && dry && free

def lightAt (s : Session) (p : Pos) : Nat := Id.run do
  let sub := Daylight.skySubtraction s.worldTime
  if Ground.openSky s.game.world p (· != .air) then
    if 15-sub ≥ 9 || !s.torches.any (fun t =>
        (t.cell.x-p.x).natAbs+(t.cell.y-p.y).natAbs+(t.cell.z-p.z).natAbs ≤ 13) then return 15-sub
  let anchor := Geometry.sceneAnchor p
  let bytes := TorchLight.volume s.game.world anchor s.torches
  let i := TorchLight.fieldIndex (p.x-anchor.x+32).toNat (p.y-anchor.y+16).toNat (p.z-anchor.z+32).toNat
  let value := bytes[i]!.toNat
  return Daylight.effective (value/16) (value%16) sub

private def overlaps (b other : Body) (r h : Int) : Bool :=
  (b.x-other.x).natAbs < (radius+r).toNat && (b.z-other.z).natAbs < (radius+r).toNat &&
    b.y < other.y+h && other.y < b.y+height

private def blockedByMob (s : Session) (b : Body) :=
  s.pigs.pig.any (fun p => overlaps b p.body Pigs.radius Pigs.height) ||
    s.creatures.mob.any (fun m => overlaps b m.body Physics.radius Physics.height)

private def distanceSq (a b : Body) := (a.x-b.x)^2+(a.y-b.y)^2+(a.z-b.z)^2

def spawn (s : Session) (world : World) (time : Nat) (player : Body) (serial : Nat) : Option Grazers.Animal := do
  guard (!world.generator.isNether)
  let offsets : Array (Int × Int) := #[(0,26),(23,18),(-26,0),(-20,-21),(0,-26),(21,-19),(26,0),(-19,23)]
  let (dx,dz) := offsets[serial%offsets.size]!
  let p := player.cell
  ([0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6,7,-7,8,-8] : List Int).findSome? fun dy => do
    let cell : Pos := ⟨p.x+dx,p.y+dy,p.z+dz⟩
    let b := Physics.spawn cell
    guard (world.get {cell with y := cell.y-1} == .grass)
    guard (distanceSq player b ≥ 24000^2 && distanceSq (Physics.spawn s.spawnPoint) b ≥ 24000^2)
    let dry := !(world.get cell).isWater && !(world.get {cell with y := cell.y+1}).isWater
    guard (spawnRule true (lightAt s cell) (Grazers.clear height world b) dry (!blockedByMob s b))
    let n := Grazers.randomWord (time+17*serial+31*cell.x.natAbs+43*cell.z.natAbs)
    return {body := b,yaw := (n%8)*45,yieldCount := ⟨(n/257)%3,Nat.mod_lt _ (by decide)⟩}

def tick (old s : Session) : Session :=
  if s.health == 0 || Rails.carrying s.carts .cow then s else
  let player := Survival.body s
  let (pa,herd) := Grazers.encounter height (spawn s) s.game.world s.worldTime (Survival.body old) player s.cows (lightAt s)

  let accept := !s.ridingBoat.isSome && !s.ridingCart.isSome && !s.creatures.mob.any (fun m => Contact.overlap pa m.body) &&
    !s.pigs.pig.any (fun p => Pigs.touches pa p.body)
  let actual := if accept then pa else player
  let crowded := fun b => blockedByMob s b || Grazers.touches height actual b
  let nextCow := herd.animal.bind fun c =>
    if !(crowded c.body) then some c else
      let b := c.body

      let shifts : List (Physics.Axis × Int) := [(.x,900),(.x,-900),(.z,900),(.z,-900)]
      let escaped := shifts.findSome? fun (axis,delta) =>
        let half := Grazers.slide height s.game.world b axis (delta/2)
        let moved := Grazers.slide height s.game.world half axis (delta/2)
        if !(crowded moved) && Grazers.clear height s.game.world moved then some {c with body := moved} else none
      escaped.orElse fun _ => do
        let prev ← s.cows.animal
        guard (!(crowded prev.body) && Grazers.clear height s.game.world prev.body)
        return {c with body := prev.body}
  {s with cows := {herd with animal := nextCow}, body := some actual, player := if canStand s.game.world actual.cell then actual.cell else s.player}

theorem tick_safe (old s : Session) (valid : s.WellFormed) : (tick old s).WellFormed := by
  have standing (p : Pos) : canStand s.game.world (if canStand s.game.world p then p else s.player) = true := by
    split <;> first | assumption | exact valid.standing
  unfold tick
  split
  · exact valid
  · exact ⟨valid.addressed,standing _,valid.slotValid,valid.aimMin,valid.aimMax⟩

def punch (s : Session) (yaw pitch : Int) : Session := Id.run do
  if s.health == 0 then return s
  let some cow := s.cows.animal | return s
  let name := (Workbench.hotbarStack s).name
  let r := Grazers.punch height s.game.world (Survival.body s) yaw pitch (Tools.playerMelee name (Survival.body s).vy) s.cows
  if !r.landed then return s
  let next := Workbench.wearPick s (Tools.combatWear name)
  let poses := if r.state.animal.isNone then s.deathPoses.push (DeathPose.start .cow cow.body cow.yaw) else s.deathPoses
  return {next with cows := r.state, deathPoses := poses, drops := Drops.spawn s.drops cow.body.cell leather r.yield}

def milk (s : Session) (yaw pitch : Int) : Option Session :=
  if s.cows.animal.any (fun c => (hit s.game.world (Survival.body s).eye yaw pitch c).isSome) then
    (Buckets.swapSelected s Buckets.empty milkBucket).map fun next => {next with message := "Milked cow."}
  else none

theorem milk_preserves (s t : Session) (yaw pitch : Int) (ok : milk s yaw pitch = some t) :
    let w := Workbench.layout s
    t.crafting.slots = w.slots.set! w.hotbar (Crafting.Stack.of milkBucket 1) ∧
      t.crafting.held = w.held ∧ t.cows = s.cows ∧ t.game.world = s.game.world := by
  unfold milk at ok
  split at ok
  · let w := Workbench.layout s
    by_cases matched : (s.health > 0 && w.slots[w.hotbar]? == some (Crafting.Stack.of Buckets.empty 1)) = true
    · simp only [Buckets.swapSelected,← show w = Workbench.layout s from rfl,matched,ite_true,Option.map_some,Option.some.injEq] at ok
      subst t
      exact ⟨rfl,rfl,rfl,rfl⟩
    · simp [Buckets.swapSelected,← show w = Workbench.layout s from rfl,matched] at ok
  · cases ok

end Voxel.Cows
