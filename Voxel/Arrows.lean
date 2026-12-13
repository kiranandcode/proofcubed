import Voxel.Physics
import Voxel.Rails
import Voxel.Sight

namespace Voxel.Arrows
open Lean

inductive Owner where | player | skeleton | resident (id : Nat) deriving Inhabited, BEq, Repr, ToJson, FromJson
inductive Victim where | player | walker | skeleton | pig | cow | spider | sheep | resident (id : Nat) deriving Inhabited, BEq, Repr

structure Arrow where
  owner : Owner := .player
  pos : Pos
  velocity : Pos
  age : Nat := 0
  embedded : Option Pos := none
  groundTicks : Nat := 0
  deriving Inhabited, BEq, Repr, ToJson, FromJson

structure Skeleton where
  body : Physics.Body
  yaw : Int := 0
  health : Nat := 20
  cooldown : Nat := 15
  hurt : Nat := 0
  deriving Inhabited, BEq, Repr, ToJson, FromJson

structure State where
  arrows : Array Arrow := #[]
  skeleton : Option Skeleton := none
  spawnWait : Nat := 300
  serial : Nat := 0
  deriving Inhabited, BEq, Repr, ToJson, FromJson

structure Target where
  who : Victim
  lo : Pos
  hi : Pos
  deriving Inhabited

def vector (p : Pos) : Sight.Point := (p.x,p.y,p.z)
def plus (p q : Pos) : Pos := ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩
def cell (p : Pos) : Pos := ⟨p.x/1000,p.y/1000,p.z/1000⟩

def target (who : Victim) (b : Physics.Body) (radius height : Int) : Target :=
  ⟨who,⟨b.x-radius-300,b.y-300,b.z-radius-300⟩,⟨b.x+radius+300,b.y+height+300,b.z+radius+300⟩⟩

def entry (a : Arrow) (t : Target) : Option Rat :=
  Sight.boxEntry (vector a.pos) (vector a.velocity) (vector t.lo) (vector t.hi)

def visibleImpact (w : World) (a : Arrow) (t : Target) : Option Rat :=
  match entry a t with
  | none => none
  | some d => if Sight.clear w (vector a.pos) (vector (plus a.pos a.velocity)) d then some d else none

theorem visibleImpact_clear {w : World} {a : Arrow} {t : Target} {d : Rat}
    (h : visibleImpact w a t = some d) :
    entry a t = some d ∧ Sight.clear w (vector a.pos) (vector (plus a.pos a.velocity)) d = true := by
  unfold visibleImpact at h
  split at h
  · contradiction
  · split at h
    · cases h
      exact ⟨by assumption,by assumption⟩
    · contradiction

private def eligible (a : Arrow) (who : Victim) : Bool :=
  let sender : Victim := match a.owner with | .player => .player | .skeleton => .skeleton | .resident id => .resident id
  a.age+1 ≥ 5 || who != sender

def nearest (w : World) (a : Arrow) (targets : Array Target) : Option Victim := Id.run do
  let mut first : Option (Rat × Victim) := none
  for t in targets do
    if !eligible a t.who then continue
    if let some d := visibleImpact w a t then
      if first.all (fun p => d < p.1) then first := some (d,t.who)
  return first.map Prod.snd

def impactPoint (a : Arrow) (d : Rat) : Pos :=
  let atCoord := fun (p v : Int) => p+(v*d.num).tdiv d.den
  ⟨atCoord a.pos.x a.velocity.x,atCoord a.pos.y a.velocity.y,atCoord a.pos.z a.velocity.z⟩

def obstacle (w : World) (a : Arrow) : Option (Rat × Pos) := Id.run do
  let endPos := plus a.pos a.velocity
  if Sight.clear w (vector a.pos) (vector endPos) then return none
  let first := cell a.pos; let last := cell endPos
  let mut hit : Option (Rat × Pos) := none
  for dx in [:(first.x-last.x).natAbs+1] do
    for dy in [:(first.y-last.y).natAbs+1] do
      for dz in [:(first.z-last.z).natAbs+1] do
        let p : Pos := ⟨min first.x last.x+dx,min first.y last.y+dy,min first.z last.z+dz⟩
        if (w.get p).passable then continue
        let lo : Pos := ⟨p.x*1000,p.y*1000,p.z*1000⟩
        if let some d := Sight.boxEntry (vector a.pos) (vector a.velocity) (vector lo) (vector (plus lo ⟨1000,1000,1000⟩)) then
          if hit.all (fun h => d < h.1) then hit := some (d,p)
  return hit

def fly (a : Arrow) (wet : Bool) : Arrow :=
  let drag := fun (v : Int) => (v*(if wet then 80 else 99)).tdiv 100
  {a with pos := plus a.pos a.velocity,age := a.age+1,
          velocity := ⟨drag a.velocity.x, drag a.velocity.y-30, drag a.velocity.z⟩}

inductive Flight where | moving (a : Arrow) | hit (who : Victim) | gone deriving Inhabited, BEq

def step (w : World) (targets : Array Target) (a : Arrow) : Flight := Id.run do
  if let some p := a.embedded then
    if !(w.get p).passable then
      if a.groundTicks+1 ≥ 1200 then return .gone
      return .moving {a with groundTicks := a.groundTicks+1}
    return .moving {a with
      embedded := none, groundTicks := 0, age := 0
      velocity := ⟨a.velocity.x.tdiv 6,a.velocity.y.tdiv 6,a.velocity.z.tdiv 6⟩}
  if let some victim := nearest w a targets then return .hit victim
  if let some (d,p) := obstacle w a then
    return .moving {a with pos := impactPoint a d,embedded := some p,groundTicks := 0}
  return .moving (fly a ((w.get (cell a.pos)).isWater))

def damage : Nat := 4

theorem arrow_damage_le (health : Nat) : health - damage ≤ health := Nat.sub_le _ _
theorem flight_displaces (a : Arrow) (wet : Bool) : (fly a wet).pos = plus a.pos a.velocity := rfl

private def normal (seed channel : Nat) : Float :=
  let uniform := fun (tag : Nat) => ((hash (seed,channel,tag)).toNat%16777216+1).toFloat/16777217
  (-2*(uniform 0).log).sqrt * (6.283185307179586*uniform 1).cos

def trajectory (delta : Pos) (speed spread seed : Nat) : Pos :=
  let fx := delta.x.toInt64.toFloat; let fy := delta.y.toInt64.toFloat; let fz := delta.z.toInt64.toFloat
  let norm := max 1 (fx*fx+fy*fy+fz*fz).sqrt
  let component := fun (f : Float) (i : Nat) => ((f/norm+0.0075*spread.toFloat*normal seed i)*speed.toFloat).round.toInt64.toInt
  ⟨component fx 0,component fy 1,component fz 2⟩

def launch (b : Physics.Body) (yaw pitch : Int) (seed : Nat) : Arrow :=
  let (x,y,z) := b.eye
  let (vx,vy,vz) := Sight.rayDelta yaw pitch 1500
  let (sx,_,sz) := Sight.rayDelta (yaw+90) 0 160
  ⟨.player,⟨x+sx,y-100,z+sz⟩,trajectory ⟨vx,vy,vz⟩ 1500 1 seed,0,none,0⟩

end Voxel.Arrows
