import Voxel.CartMotion
import Voxel.Survival
import Voxel.Reachability

namespace Voxel.CartLiving
open Rails Physics

abbrev Actor := Option Passenger

private structure Living where
  who : Actor
  body : Body
  width : Float
  height : Float

private def locate (s : Session) (who : Actor) : Option Living := do
  let make := fun b (w h : Float32) => some (Living.mk who b (w.toFloat/2) h.toFloat)
  match who with
  | none => guard (s.health > 0); make (Survival.body s) 0.6 1.8
  | some .walker => make (← s.creatures.mob).body 0.6 1.8
  | some .skeleton => make (← s.ranged.skeleton).body 0.6 1.8
  | some .spider => make (← s.spider).body 1.4 0.9
  | some .pig => make (← s.pigs.pig).body 0.9 0.9
  | some .cow => make (← s.cows.animal).body 0.9 1.3
  | some .sheep => make (← s.sheep.animal).body 0.9 1.3
  | some (.resident id) =>
    let m := (← s.residents.find? (·.id == id)).mob
    if m.kind == .spiderSpawner then make m.body 1.4 0.9 else make m.body 0.6 1.8

private def all (s : Session) : Array Actor :=
  #[none,some .walker,some .skeleton,some .spider,some .pig,some .cow,some .sheep] ++
    s.residents.map fun a => some (.resident a.id)

def presentMobs (s : Session) : Array Passenger :=
  (all s).filterMap fun who => who.bind fun id => if (locate s who).isSome then some id else none

def beforeCart (c : Cart) : Actor → Bool
  | none => c.playerEarlier
  | some id => c.earlierMobs.all (·.contains id)

theorem later_mob (c : Cart) (ids : Array Passenger) (h : c.earlierMobs = some ids)
    (id : Passenger) : beforeCart c (some id) = ids.contains id := by simp [beforeCart,h]

private def setBody (s : Session) (who : Actor) (b : Body) : Session := match who with
  | none => {s with body := some b}
  | some .walker => {s with creatures := {s.creatures with mob := s.creatures.mob.map fun m => {m with body := b}}}
  | some .skeleton => {s with ranged := {s.ranged with skeleton := s.ranged.skeleton.map fun m => {m with body := b}}}
  | some .spider => {s with spider := s.spider.map fun m => {m with body := b}}
  | some .pig => {s with pigs := {s.pigs with pig := s.pigs.pig.map fun m => {m with body := b}}}
  | some .cow => {s with cows := {s.cows with animal := s.cows.animal.map fun m => {m with body := b}}}
  | some .sheep => {s with sheep := {s.sheep with animal := s.sheep.animal.map fun m => {m with body := b}}}
  | some (.resident id) => {s with residents := s.residents.map fun m =>
      if m.id == id then {m with mob := m.mob.setBody b} else m}

private def blocks (v : Int) := v.toInt64.toFloat/1000
private def milli (v : Float) := (v*1000).round.toInt64.toInt

private def Living.bounds (a : Living) : CartMotion.Box :=
  let x := blocks a.body.x
  let z := blocks a.body.z
  let y := blocks a.body.y
  ⟨x-a.width,x+a.width,y,y+a.height,z-a.width,z+a.width⟩

private def own (s : Session) (j : Nat) (c : Cart) : Actor → Bool
  | none => s.ridingCart == some j
  | some m => c.passenger == some m

def hulls (s : Session) (j : Nat) (previous : Option Session := none) (pending : Array Actor := #[]) : Array CartMotion.Box := Id.run do
  let some c := s.carts[j]? | return #[]
  return (all s).filterMap fun who => do
    guard (!own s j c who)
    let now ← locate s who
    if pending.contains who then return ((previous.bind fun prior => locate prior who).getD now).bounds
    return now.bounds

private def near (b : CartMotion.Box) (c : CartKinematics) : Bool :=
  let r := (0.98 : Float32).toFloat/2+(0.2 : Float32).toFloat
  let h := (0.7 : Float32).toFloat/2
  b.x₀ < c.x+r && b.x₁ > c.x-r && b.z₀ < c.z+r && b.z₁ > c.z-r && b.y₀ < c.y+h && b.y₁ > c.y-h

def canBoard (livingMob empty available rideable : Bool) (vx vz : Float) : Bool :=
  livingMob && empty && available && rideable && vx*vx+vz*vz > 0.01

theorem board_requires_free (mob empty available rideable : Bool) (vx vz : Float)
    (accepted : canBoard mob empty available rideable vx vz = true) :
    empty = true ∧ available = true ∧ rideable = true := by
  simp only [canBoard,Bool.and_eq_true] at accepted
  exact ⟨accepted.1.1.1.2,accepted.1.1.2,accepted.1.2⟩

def passengerAfter (target previous : Actor) (playerMounted alreadyRiding storage : Bool) (vx vz : Float) : Actor :=
  if canBoard target.isSome (previous.isNone && !playerMounted) (!alreadyRiding) (!storage) vx vz
  then target else previous

theorem occupied_keeps_passenger (target : Actor) (p : Passenger) (player riding storage : Bool) (vx vz : Float) :
    passengerAfter target (some p) player riding storage vx vz = some p := by
  simp [passengerAfter,canBoard]

theorem player_never_autoboards (previous : Actor) (p r cargo : Bool) (vx vz : Float) :
    passengerAfter none previous p r cargo vx vz = previous := by simp [passengerAfter,canBoard]

theorem storage_keeps_passenger (target previous : Actor) (p r : Bool) (vx vz : Float) :
    passengerAfter target previous p r true vx vz = previous := by simp [passengerAfter,canBoard]

def push (dx dz : Float) : Float × Float :=
  let separation := (dx*dx + dz*dz).sqrt
  let overlap := max 0 (1-separation)
  let strength := 0.08 * overlap / max 0.01 separation
  (dx*strength,dz*strength)

private def contact (s : Session) (j : Nat) (a : Living) : Session := Id.run do
  let some c := s.carts[j]? | return s
  if own s j c a.who then return s
  let m := CartMotion.state s.rails c
  unless near a.bounds m do return s
  let already := match a.who with
    | none => s.ridingCart.isSome || s.ridingBoat.isSome
    | some mob => Rails.carrying s.carts mob
  let passenger := passengerAfter a.who c.passenger (s.ridingCart == some j) already (!c.rideable) m.vx m.vz
  let (x,z) := push (blocks a.body.x-m.x) (blocks a.body.z-m.z)
  let c := {c with passenger}
  let c := if x == 0 && z == 0 then c else
    CartMotion.saveVelocity s.rails c {m with vx := m.vx-x,vz := m.vz-z}
  let s := {s with carts := s.carts.set! j c}
  if x == 0 && z == 0 then return s

  let b := a.body
  return setBody s a.who {b with impulseX := b.impulseX + milli (x/4*0.4), impulseZ := b.impulseZ + milli (z/4*0.4)}

private def changed (s n : Session) : Session :=
  {s with body := n.body,carts := n.carts,pigs := n.pigs,cows := n.cows,sheep := n.sheep,
          spider := n.spider,creatures := n.creatures,ranged := n.ranged,residents := n.residents}

def visit (s : Session) (actors : Array Actor) : Session := Id.run do
  let mut n := s
  for who in actors do
    for j in [:s.carts.size] do
      if let some a := locate n who then n := contact n j a
  return changed s n

def contacts (s : Session) : Session :=
  if s.carts.isEmpty || !RailPower.pulse s.worldTime then s else visit s (all s)

theorem contacts_safe (s : Session) (h : s.WellFormed) : (contacts s).WellFormed := by
  unfold contacts
  split
  · exact h
  · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

def seatPassenger (s : Session) (c : Cart) : Session := Id.run do
  let some id := c.passenger | return s
  let some a := locate s (some id) | return s
  let m := CartMotion.state s.rails c
  return setBody s (some id) {a.body with
    x := milli m.x,y := milli (m.y-(0.3 : Float32).toFloat),z := milli m.z
    vy := 0,impulseX := 0,impulseZ := 0,grounded := false}

def seat (s : Session) (position := true) : Session := Id.run do
  let mut n := s
  let mut held : Array Passenger := #[]
  for i in [:s.carts.size] do
    let c := s.carts[i]!
    let some id := c.passenger | continue
    match locate n (some id) with
    | none => n := {n with carts := n.carts.set! i {c with passenger := none}}
    | some _ =>
      if held.contains id || !c.rideable || s.ridingCart == some i then
        n := {n with carts := n.carts.set! i {c with passenger := none}}
      else
        held := held.push id
        if position then n := seatPassenger n c
  return changed s n

theorem seat_safe (s : Session) (h : s.WellFormed) : (seat s).WellFormed :=
  ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

def eject (s : Session) (riders : Array (Actor × CartKinematics)) : Session :=
  changed s <| riders.foldl (init := s) fun n (who,m) =>
    match locate n who with
    | none => n
    | some a => setBody n who {a.body with x := milli m.x,y := milli (m.y+(0.7 : Float32).toFloat/2),z := milli m.z}

end Voxel.CartLiving
