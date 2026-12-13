import Voxel.WalkerMelee
import Voxel.Contact
import Voxel.Daylight
import Voxel.Sight

namespace Voxel.Creatures
open Lean Physics

structure Creature where
  body : Body := {}
  yaw : Int := 0
  attackCooldown : Nat := 0
  targeting : Bool := false
  fleeTicks : Nat := 0
  health : Nat := 20
  hurtTicks : Nat := 0
  deriving Repr, Inhabited, BEq, ToJson

instance : FromJson Creature where
  fromJson? j := do
    let merged := (Json.mkObj [("health", toJson (6 : Nat)), ("hurtTicks", toJson (0 : Nat)), ("targeting", toJson true)]).mergeObj j
    let hp : Nat ← merged.getObjValAs? Nat "health"
    if hp == 0 || hp > 20 then throw "Invalid walker health"
    return {body := ← j.getObjValAs? Body "body", yaw := ← j.getObjValAs? Int "yaw",
            attackCooldown := ← j.getObjValAs? Nat "attackCooldown",
            targeting := ← merged.getObjValAs? Bool "targeting",
            fleeTicks := ← j.getObjValAs? Nat "fleeTicks", health := hp,
            hurtTicks := ← merged.getObjValAs? Nat "hurtTicks"}

structure State where
  mob : Option Creature := none
  wait : Nat := 300
  attempt : Nat := 0
  deriving Repr, Inhabited, BEq, ToJson, FromJson

structure Result where
  state : State
  damage : Nat
  deriving Repr, Inhabited

def night (t : Nat) : Bool := Daylight.ratio (Daylight.luantiTime t) ≤ 350

private def horizontalDistanceSq (a b : Body) : Int :=
  let x := a.x-b.x; let z := a.z-b.z
  x*x+z*z

def sheltered (home : Pos) (player : Body) : Bool :=
  horizontalDistanceSq (Physics.spawn home) player ≤ 16000000

private def close (a b : Body) (range : Int) : Bool :=
  horizontalDistanceSq a b ≤ range*range && (a.y-b.y).natAbs < 1500

def nearby (player : Body) (m : Creature) : Bool := close player m.body 2400

private def lineClear (w : World) (player walker : Body) : Bool :=
  let (x,y,z) := player.eye
  Sight.clear w (walker.x,walker.y+1530,walker.z) (x,y+120,z)

def repel (w : World) (player : Body) (s : State) : State :=
  match s.mob with
  | none => s
  | some m =>
    if nearby player m && m.fleeTicks == 0 && lineClear w player m.body then
      {s with mob := some {m with fleeTicks := 125, attackCooldown := max 150 m.attackCooldown}}
    else s

private def heading (dx dz : Int) : Int :=
  let x := dx.natAbs
  let z := dz.natAbs
  if x*1000 < z*414 then (if dz ≥ 0 then 0 else 180)
  else if z*1000 < x*414 then (if dx < 0 then 90 else 270)
  else if dz ≥ 0 then (if dx < 0 then 45 else 315)
  else if dx < 0 then 135 else 225

def hitDistance (w : World) (eye : Sight.Point) (yaw pitch : Int) (m : Creature) : Option Rat :=
  let b := m.body
  Sight.hitBox w eye yaw pitch 3000 (b.x-radius,b.y,b.z-radius) (b.x+radius,b.y+height,b.z+radius)

private def hit (w : World) (eye : Sight.Point) (yaw pitch : Int) (m : Creature) : Bool :=
  (hitDistance w eye yaw pitch m).isSome

def aimed (w : World) (player : Body) (yaw pitch : Int) (s : State) : Bool :=
  match s.mob with
  | some m => hit w player.eye yaw pitch m
  | none => false

def punch (w : World) (player : Body) (yaw pitch : Int) (s : State) (damage : Nat := 1) : State :=
  match s.mob with
  | none => s
  | some m =>
    if m.hurtTicks != 0 || !hit w player.eye yaw pitch m then s
    else if m.health ≤ damage then {s with mob := none, wait := 350}
    else
      let away := heading (m.body.x-player.x) (m.body.z-player.z)
      let b := Contact.knock m.body player away
      {s with mob := some {m with body := b, health := m.health-damage, hurtTicks := 15}}

theorem punch_miss (w : World) (player : Body) (yaw pitch : Int) (s : State)
    (miss : aimed w player yaw pitch s = false) : punch w player yaw pitch s = s := by
  cases hm : s.mob <;> simp_all [aimed, punch]

theorem punch_cooldown (w : World) (player : Body) (yaw pitch : Int) (s : State) (m : Creature)
    (current : s.mob = some m) (hurt : m.hurtTicks > 0) : punch w player yaw pitch s = s := by
  have nonzero : m.hurtTicks ≠ 0 := by omega
  simp [punch, current, nonzero]

theorem punch_survives (w : World) (player : Body) (yaw pitch : Int) (s : State) (m : Creature)
    (current : s.mob = some m) (healthy : 1 < m.health) :
    (punch w player yaw pitch s).mob.isSome = true := by
  simp only [punch, current]
  split
  · simp [current]
  · simp [Nat.not_le_of_lt healthy]

private def emerge (w : World) (player : Body) (attempt : Nat) : Option Creature :=
  if w.generator.isNether then none else
  let offsets : Array (Int × Int) :=
    #[(10,0),(7,7),(0,10),(-7,7),(-10,0),(-7,-7),(0,-10),(7,-7)]
  let (dx,dz) := offsets[attempt%8]!
  let p := player.cell

  ([0,1,-1,2,-2,3,-3,4,-4,-5,-6] : List Int).findSome? fun dy =>
    let b := Physics.spawn ⟨p.x+dx,p.y+dy,p.z+dz⟩
    if Physics.canOccupy w b && Physics.supported w b then
      some {body := b, yaw := heading (player.x-b.x) (player.z-b.z)}
    else none

private def advance (w : World) (t : Nat) (player : Body) (m : Creature) : Creature :=
  let fleeing := m.fleeTicks > 0
  let direction := heading (player.x-m.body.x) (player.z-m.body.z)
  let yaw := if fleeing then (direction+180)%360 else direction
  let move := fleeing || (m.targeting && t%2 == 0 && !close player m.body 700)
  let jump := Physics.eyeInWater w m.body || move && m.body.grounded && t%24 == 0 && Id.run do
    let (dx,dz) := Physics.horizontal {forward := 1, yaw}
    return !Physics.canOccupy w {m.body with x := m.body.x+2*dx, z := m.body.z+2*dz}
  let r := Physics.step w m.body {forward := if move then 1 else 0, yaw, jump}
  {m with body := r.body, yaw, fleeTicks := m.fleeTicks-1,
          hurtTicks := m.hurtTicks-1}

def active (w : World) (t : Nat) (player : Body) (m : Creature) (s : State) : Result :=
  if horizontalDistanceSq player m.body > 1024000000 || !canOccupy w m.body then
    ⟨{s with mob := none, wait := 200}, 0⟩
  else
    let edge := WalkerMelee.clockEdge t
    let bounds := WalkerMelee.Bounds.ofBodies player m.body
    let visible := fun _ : Unit => lineClear w player m.body
    let target := m.targeting || (edge && WalkerMelee.acquire bounds visible)
    let moved := advance w t player {m with targeting := target}

    let frame : WalkerMelee.Frame := ⟨edge && m.targeting,m.fleeTicks != 0,visible,bounds⟩
    let attack := WalkerMelee.tick frame m.attackCooldown
    ⟨{s with mob := some {moved with attackCooldown := attack.cooldown}},attack.damage⟩

def tick (w : World) (worldTime : Nat) (home : Pos) (player : Body) (state : State) : Result :=
  if !night worldTime || sheltered home player then ⟨{},0⟩ else
    match state.mob with
    | some m => active w worldTime player m state
    | none => if state.wait > 0 then ⟨{state with wait := state.wait-1},0⟩ else
      ⟨{mob := emerge w player state.attempt, wait := 100, attempt := (state.attempt+1)%8},0⟩

@[simp] theorem daylight_safe (w : World) (t : Nat) (home : Pos) (player : Body) (s : State)
    (day : night t = false) : (tick w t home player s).damage = 0 ∧ (tick w t home player s).state.mob = none := by
  simp [tick,day]

@[simp] theorem sanctuary_safe (w : World) (t : Nat) (home : Pos) (player : Body) (s : State)
    (safe : sheltered home player = true) : (tick w t home player s).damage = 0 := by simp [tick,safe]

theorem damage_bound (w : World) (t : Nat) (home : Pos) (player : Body) (s : State) :
    (tick w t home player s).damage ≤ 5 := by
  simp only [tick]
  split
  · decide
  · split
    · simp only [active]; split
      · exact Nat.zero_le _
      · exact WalkerMelee.damage_bound _ _
    · split <;> exact Nat.zero_le _

private theorem emerge_clear (w : World) (player : Body) (attempt : Nat) (m : Creature)
    (found : emerge w player attempt = some m) : canOccupy w m.body = true := by
  unfold emerge at found
  split at found
  · contradiction
  obtain ⟨dy,_,hit⟩ := List.exists_of_findSome?_eq_some found
  dsimp only at hit
  split at hit
  · rename_i safe
    cases hit
    simp only [Bool.and_eq_true] at safe
    exact safe.1
  · cases hit

private theorem advance_clear (w : World) (t : Nat) (player : Body) (m : Creature)
    (clear : canOccupy w m.body = true) : canOccupy w (advance w t player m).body = true := by
  dsimp only [advance]
  exact Physics.step_clear w m.body _ clear

theorem tick_clear (w : World) (t : Nat) (home : Pos) (player : Body) (s : State) (m : Creature)
    (found : (tick w t home player s).state.mob = some m) : canOccupy w m.body = true := by
  unfold tick at found
  split at found
  · cases found
  · split at found
    · unfold active at found
      split at found
      · cases found
      · rename_i live
        simp at live
        dsimp only at found
        cases found
        exact advance_clear _ _ _ _ live.2
    · split at found
      · simp_all
      · exact emerge_clear _ _ _ _ found

structure Encounter where
  player : Body
  state : State
  damage : Nat
  side : Int

def encounterTick (w : World) (t : Nat) (home : Pos) (player : Body) (s : State) (seated : Bool) : Result :=
  if seated then ⟨s,0⟩ else tick w t home player s

def encounter (w : World) (t : Nat) (home : Pos) (old player : Body) (yaw : Int) (s : State) (seated := false) : Encounter :=
  let r := encounterTick w t home player s seated
  match r.state.mob with
  | none => ⟨player,r.state,0,1⟩
  | some m =>
    let oldMob := (s.mob.map Creature.body).getD m.body
    let contacts := Contact.resolve w old oldMob player m.body
    let pa := contacts.1
    match contacts.2 with
    | none => ⟨pa,{r.state with mob := none, wait := 200},0,1⟩
    | some mob =>
      let state := {r.state with mob := some {m with body := mob}}
      let right := horizontal {strafe := 1, yaw}
      let side := if right.1*(mob.x-pa.x)+right.2*(mob.z-pa.z) < 0 then -1 else 1
      let landed := old.y ≥ oldMob.y+height && pa.y == mob.y+height && player.vy < 0
      let impact := if landed then fallDamage player.vy.natAbs else 0
      let body := if r.damage > 0 then Contact.knock pa mob ((yaw+180)%360) else pa
      ⟨body,state,r.damage+impact,side⟩

theorem encounter_clear (w : World) (t : Nat) (home : Pos) (old player : Body) (yaw : Int)
    (s : State) (clear : canOccupy w player = true) (seated := false) :
    canOccupy w (encounter w t home old player yaw s seated).player = true := by
  cases hm : (encounterTick w t home player s seated).state.mob with
  | none => simpa only [encounter, hm] using clear
  | some m =>
    have safe := Contact.resolve_clear w old ((s.mob.map Creature.body).getD m.body) player m.body clear
    simp only [encounter, hm]
    split
    · exact safe
    · dsimp only
      split <;> exact safe

end Voxel.Creatures
