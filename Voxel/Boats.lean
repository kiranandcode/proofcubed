import Voxel.VehicleDamage
import Voxel.Physics
import Voxel.Sight

namespace Voxel.Boats
open Lean

def item := "boats:boat"

structure Hull where
  x : Int
  y : Int
  z : Int
  yaw : Int := 0
  speed : Int := 0
  vy : Int := 0
  damage : VehicleDamage.Counter := 0
  deriving Inhabited, BEq, Repr, ToJson

instance : FromJson Hull where
  fromJson? j := do
    let fields ← j.getObj?
    let damage : VehicleDamage.Counter ← if fields.contains "damage" then j.getObjValAs? VehicleDamage.Counter "damage" else do
      let health ← j.getObjValAs? Nat "health"
      if health == 0 || health > 3 then throw "Invalid legacy boat health"
      pure ⟨(3-health)*10, by omega⟩
    return {x := ← j.getObjValAs? Int "x",y := ← j.getObjValAs? Int "y",z := ← j.getObjValAs? Int "z",
            yaw := ← j.getObjValAs? Int "yaw",speed := ← j.getObjValAs? Int "speed",vy := ← j.getObjValAs? Int "vy",damage}

def radius : Int := 780
def height : Int := 530

def seat (b : Hull) : Physics.Body := {x := b.x, y := b.y+120, z := b.z}

def clear (w : World) (b : Hull) : Bool :=
  Physics.clearVolume w (b.x-radius) (b.x+radius) b.y (b.y+height) (b.z-radius) (b.z+radius)

def overlaps (a b : Hull) : Bool :=
  (a.x-b.x).natAbs < 2*radius && (a.z-b.z).natAbs < 2*radius && (a.y-b.y).natAbs < height

def waterline (w : World) (b : Hull) : Option Int := Id.run do
  for dy in [1,0,-1] do
    let p : Pos := ⟨b.x/1000,b.y/1000+dy,b.z/1000⟩
    let h := w.waterHeightAt p
    if h > 0 && 1000*p.y ≤ b.y+height && b.y ≤ 1000*p.y+h+130 then return some (1000*p.y+h)
  return none

private def drag (v : Int) (amount : Nat) : Int := v.sign * (v.natAbs-amount : Nat)

private def stepCandidate (w : World) (b : Hull) (input : Physics.Input) (occupied : Bool) : Hull × Bool := Id.run do
  let water := waterline w b
  let turn := if occupied then max (-1) (min 1 input.strafe) else 0
  let throttle := if occupied && water.isSome then max (-1) (min 1 input.forward) else 0
  let yaw := (b.yaw+3*turn)%360
  let speed := max (-64) (min 142 (drag b.speed (if water.isSome then 2 else 12) + 5*throttle))
  let vy := match water with
    | some top => max (-60) (min 60 ((top-190-b.y)/4))
    | none => max (-180) (b.vy-8)
  let legal := fun hull => clear w hull && (!occupied || Physics.canOccupy w (seat hull))
  let up := {b with y := b.y+vy,yaw,speed,vy}
  let boundary := if vy < 0 then b.y-b.y%1000 else b.y+(-(b.y+height))%1000
  let clipped := {b with y := boundary,yaw,speed,vy := 0}
  let a := if legal up then up else if legal clipped then clipped else {b with yaw,speed,vy := 0}
  let (dx,dz) := Physics.horizontal {yaw,forward := 1}
  let (fx,fz) := if water.isSome then Physics.currentAt w ⟨a.x/1000,a.y/1000,a.z/1000⟩ else (0,0)
  let next := {a with x := a.x+dx*speed/86+fx, z := a.z+dz*speed/86+fz}
  if legal next then return (next,false)

  let impact := !clear w next && (next.x-a.x)^2 + (next.z-a.z)^2 > 60^2
  return ({a with speed := 0},impact)

def motion (w : World) (b : Hull) (input : Physics.Input) (occupied : Bool)
    (free : Hull → Bool) : Hull × Bool :=
  let next := stepCandidate w b input occupied
  if clear w next.1 && free next.1 && (!occupied || Physics.canOccupy w (seat next.1)) then next else (b,false)

def step (w : World) (b : Hull) (input : Physics.Input) (occupied : Bool)
    (free : Hull → Bool := fun _ => true) : Hull := (motion w b input occupied free).1

theorem step_clear (w : World) (b : Hull) (i : Physics.Input) (occupied : Bool) (free : Hull → Bool)
    (wasClear : clear w b = true) : clear w (step w b i occupied free) = true := by
  simp only [step,motion]
  split <;> simp_all

theorem step_rider_clear (w : World) (b : Hull) (i : Physics.Input) (free : Hull → Bool)
    (safe : Physics.canOccupy w (seat b) = true) :
    Physics.canOccupy w (seat (step w b i true free)) = true := by
  simp only [step,motion]
  split <;> simp_all

theorem step_avoids (w : World) (b : Hull) (i : Physics.Input) (occupied : Bool) (free : Hull → Bool)
    (ok : free b = true) : free (step w b i occupied free) = true := by
  simp only [step,motion]
  split <;> simp_all

def valid (b : Hull) : Bool :=
  b.speed.natAbs ≤ 142 && b.vy.natAbs ≤ 180 && 0 ≤ b.yaw && b.yaw < 360

end Voxel.Boats
