import Voxel.Contact
import Voxel.Sight

namespace Voxel.Spider
open Lean Physics

def radius : Int := 700
def height : Int := 900

structure Mob where
  body : Body
  health : Nat := 20
  yaw : Int := 0
  hostile : Bool := false
  dark : Bool := false
  cooldown : Nat := 0
  hurt : Nat := 0
  stride : Nat := 0
  loot : Nat := 0
  deriving Inhabited, BEq, ToJson, FromJson

def valid (m : Mob) : Bool :=
  m.health > 0 && m.health ≤ 20 && m.loot < 3 && m.hurt ≤ 25 && m.cooldown ≤ 50 && m.stride < 48

def clear (w : World) (b : Body) : Bool :=
  clearVolume w (b.x-radius) (b.x+radius) b.y (b.y+height) (b.z-radius) (b.z+radius)

def overlaps (b : Body) (p : Pos) : Bool :=
  b.x-radius < 1000*(p.x+1) && 1000*p.x < b.x+radius &&
  b.z-radius < 1000*(p.z+1) && 1000*p.z < b.z+radius && b.y < 1000*(p.y+1) && 1000*p.y < b.y+height

def touches (p b : Body) : Bool :=
  (p.x-b.x).natAbs < (Physics.radius+radius).toNat && (p.z-b.z).natAbs < (Physics.radius+radius).toNat &&
    p.y < b.y+height && b.y < p.y+Physics.height

def hit (w : World) (eye : Sight.Point) (yaw pitch : Int) (m : Mob) : Option Rat :=
  let b := m.body
  Sight.hitBox w eye yaw pitch 3000 (b.x-radius,b.y,b.z-radius) (b.x+radius,b.y+height,b.z+radius)

private def clip (w : World) (b target clipped : Body) : Body :=
  if clear w target then target else if clear w clipped then clipped else b

private theorem clip_clear (w : World) (b target clipped : Body) (legal : clear w b = true) :
    clear w (clip w b target clipped) = true := by
  unfold clip
  split <;> first | assumption | split <;> assumption

def slide (w : World) (b : Body) (axis : Axis) (delta : Int) : Body :=
  let move := fun (d : Int) => match axis with
    | .x => {b with x := b.x+d} | .z => {b with z := b.z+d} | .y => {b with y := b.y+d}
  let (lo,hi) := match axis with
    | .x => (b.x-radius,b.x+radius) | .z => (b.z-radius,b.z+radius) | .y => (b.y,b.y+height)
  let d := max (-750) (min 750 delta)
  let target := move d
  let clipped := move (if d > 0 then (-hi)%1000 else -(lo%1000))
  clip w b target clipped

theorem slide_clear (w : World) (b : Body) (axis : Axis) (delta : Int) (legal : clear w b = true) :
    clear w (slide w b axis delta) = true := by
  apply clip_clear
  exact legal

def aggression (previous dark : Bool) (distanceSq : Int) (release : Bool) : Bool :=
  if previous then !(release && !dark) else dark && distanceSq < 16000^2

theorem neutral_in_light (distance : Int) (release : Bool) : aggression false false distance release = false := rfl

def move (w : World) (m : Mob) (player : Body) (time : Nat) : Mob := Id.run do
  let b := m.body
  let dx := player.x-b.x
  let dz := player.z-b.z
  let distanceSq := dx*dx+dz*dz+(player.y-b.y)^2
  let rnd := (hash (time/2,m.body.cell.x,m.body.cell.z)).toNat
  let edge := time%5 == 2 || time%5 == 4
  let angry := aggression m.hostile m.dark distanceSq (edge && rnd%100 == 0)
  let yaw := if angry then ((Float.atan2 (-dx.toInt64.toFloat) dz.toInt64.toFloat)*57.2957795).round.toInt64.toInt
    else if time%150 == 0 then (rnd%8*45 : Nat) else m.yaw
  let walking := angry || time%200 < 75
  let (fx,fz) := Physics.horizontal {forward := if walking then 1 else 0,yaw}
  let leap := angry && edge && distanceSq > 2000^2 && distanceSq < 6000^2 && b.grounded && rnd%10 == 0
  let ix := if leap then fx*2 else b.impulseX
  let iz := if leap then fz*2 else b.impulseZ
  let vx := fx/(if angry then 2 else 5)+ix
  let vz := fz/(if angry then 2 else 5)+iz
  let x := slide w b .x vx
  let z := slide w x .z vz
  let wall := walking && (x.x != b.x+vx || z.z != b.z+vz)
  let vy := if leap then 8000 else if wall then 2300 else max (-24000) (b.vy-420)
  let y := slide w z .y (vy/50)
  let body := {y with
    vy := if y.y != z.y+vy/50 then 0 else vy
    impulseX := ix.tdiv 5*4, impulseZ := iz.tdiv 5*4, grounded := !clear w {y with y := y.y-1}}
  return {m with body,yaw,hostile := angry,hurt := m.hurt-1,cooldown := m.cooldown-1,
                 stride := if (b.x,b.z) == (y.x,y.z) then m.stride else (m.stride+1)%48}

end Voxel.Spider
