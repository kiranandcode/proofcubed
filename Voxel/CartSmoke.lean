import Voxel.Geometry
import Voxel.CartMotion

namespace Voxel.CartSmoke
open Geometry Rails

structure Puff where
  x : Float
  y : Float
  z : Float
  px : Float
  py : Float
  pz : Float
  vx : Float
  vy : Float
  vz : Float
  age : Nat := 0
  life : Nat

  scale : Float

  shade : Float
  deriving Inhabited, BEq, Repr

private theorem sub_one_ne (x : Int32) : (x == x - 1) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq, Int32.eq_iff_toBitVec_eq, Int32.toBitVec_sub]
  bv_decide

theorem idle_never_burns (c : Cart) (e : FurnaceCart.Engine) (h : c.engine = some e) :
    FurnaceCart.burned c.engine (some (FurnaceCart.consume e false)) = false := by
  simp [FurnaceCart.burned, h, FurnaceCart.idle_preserves_engine, sub_one_ne]

def unit (seed channel : Nat) : Float :=
  ((hash (seed,channel)).toNat % 16777216).toFloat / 16777216

def spawn (seed : Nat) (x y z : Float) : Puff :=
  let r := unit seed
  let angle := 6.283185307 * r 0
  let spread := 0.015 + r 1 * 0.025
  { x, y, z, px := x, py := y, pz := z
    vx := angle.cos * spread, vy := 0.022 + r 2 * 0.025, vz := angle.sin * spread
    life := 16 + (r 3 * 24).toUInt32.toNat, scale := 0.9 + r 4, shade := 0.35 + 0.4 * r 5 }

def step (solid : Int → Int → Int → Bool) (p : Puff) : Option Puff :=
  let grid := fun (n : Float) => n.floor.toInt64.toInt
  let x := p.x+p.vx
  let y := p.y+p.vy
  let z := p.z+p.vz
  if p.age+1 ≥ p.life || solid (grid x) (grid y) (grid z) then none else
  some {p with x,y,z,px := p.x,py := p.y,pz := p.z,
               vx := p.vx*0.91,vy := min 0.09 (p.vy+0.002),vz := p.vz*0.91,age := p.age+1}

def frame (p : Puff) : Int := 7 - ((p.age*8/p.life : Nat) : Int)

def frameUV (k : Nat) : RectUV := region (192+8*k) (ItemArt.bandRow+120) 8 8

def emitted (events : Array FurnaceCart.Exhaust) (eye : Float × Float × Float) : Array Puff := Id.run do
  let mut out := #[]
  let (ex,ey,ez) := eye
  for e in events do
    if (ex-e.x)*(ex-e.x)+(ey-e.y)*(ey-e.y)+(ez-e.z)*(ez-e.z) ≤ 256 then
      out := out.push (spawn e.salt e.x e.y e.z)
  return out

def mesh (puffs : Array Puff) (anchor : Pos) (axes : Mat4) (frac : Float) (light : Puff → Float) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for p in puffs do
    let k := frame p
    if k < 0 then continue
    let lerp := fun (a b : Float) => a+(b-a)*frac
    let c : Vec3 := ⟨lerp p.px p.x-anchor.x.toInt64.toFloat, lerp p.py p.y-anchor.y.toInt64.toFloat,
      lerp p.pz p.z-anchor.z.toInt64.toFloat⟩
    let grow := max 0 (min 1 ((p.age.toFloat+frac)/p.life.toFloat*32))
    let r := 0.1*p.scale*grow
    let corner := fun x y => cameraOffset axes c x y 0
    out := quad out (corner (-r) r) (corner r r) (corner r (-r)) (corner (-r) (-r)) (frameUV k.toNat) (p.shade*light p)
  return out

end Voxel.CartSmoke
