import Voxel.Geometry
import Voxel.RailPower

namespace Voxel.RailMesh
open Geometry Rails

private def planar (buf : ByteArray) (x y z dx dz grade wide long : Float) (uv : RectUV) : ByteArray :=
  let corner := fun (a b : Float) => (⟨x+dx*a-dz*b,y+grade*a,z+dz*a+dx*b⟩ : Vec3)
  quad buf (corner (-long) (-wide)) (corner (-long) wide) (corner long wide) (corner long (-wide)) uv

def track (t : Layout) (anchor : Pos) (board : Redstone.Circuit := {}) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  for (k,_) in t.cells do
    let p := pos k
    if (p.x-anchor.x).natAbs > 49 || (p.z-anchor.z).natAbs > 49 || (p.y-anchor.y).natAbs > 36 then continue
    let c : Cart := {cell := p,entry := (ports t p).1}
    let grade := (c.grade t).toInt64.toFloat
    if t.isDetectorRail p then
      let (u,v) := ItemArt.position ItemArt.detectorSprite
      let (dx,dz) := (c.exit t).delta
      let h := (c.height t-1000*anchor.y).toInt64.toFloat/1000 + 0.0625
      buf := planar buf ((p.x-anchor.x).toInt64.toFloat+0.5) h ((p.z-anchor.z).toInt64.toFloat+0.5)
        dx.toInt64.toFloat dz.toInt64.toFloat grade 0.5 0.5 (region u v 16 16)
      continue
    let powered := t.isPoweredRail p
    let lit := powered && RailPower.energized t board p
    for i in [:8] do
      let (ax,az) := ({c with phase := i*125} : Cart).xy t
      let (bx,bz) := ({c with phase := (i+1)*125} : Cart).xy t
      let h := (({c with phase := i*125} : Cart).height t-1000*anchor.y).toInt64.toFloat/1000 + grade*0.0625
      let x := (ax+bx-2000*anchor.x).toInt64.toFloat/2000
      let z := (az+bz-2000*anchor.z).toInt64.toFloat/2000
      let dx := (bx-ax).toInt64.toFloat/1000
      let dz := (bz-az).toInt64.toFloat/1000
      let len := (dx*dx+dz*dz).sqrt
      let a := dx/len; let b := dz/len
      if i%2 == 0 then buf := planar buf x (h+0.024) z a b grade 0.41 0.061 (tile .wood .top)
      if powered then buf := planar buf x (h+0.031) z a b grade 0.074 (len/2+0.002) (swatch (if lit then 7 else 8))
      for side in [(-0.30:Float),0.30] do
        buf := planar buf (x-side*b) (h+0.039) (z+side*a) a b grade 0.033 (len/2+0.008) (swatch (if powered then 3 else 0))
  return buf

private def box (buf : ByteArray) (world : Vec3 → Vec3) (p dim : Vec3) (uv : RectUV) : ByteArray := Id.run do
  let mut out := buf
  for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
    let (a,b,c,d) := corners p side dim.x dim.y dim.z
    out := quad out (world a) (world b) (world c) (world d) uv (if side == .yp then 1 else 0.78)
  return out

def cart (t : Layout) (c : Cart) (anchor : Pos) : ByteArray := Id.run do
  let (x,z) := c.xy t
  let (ax,az) := c.entry.delta
  let (bx,bz) := (c.exit t).delta
  let (dx,dz) := if c.freeMotion.isSome then c.entry.opposite.delta else (bx-ax,bz-az)
  let dx := dx.toInt64.toFloat; let dz := dz.toInt64.toFloat
  let len := max 1 (dx*dx+dz*dz).sqrt
  let slope := (c.grade t).toInt64.toFloat
  let co := 1/(1+slope*slope).sqrt
  let world := fun (v : Vec3) =>
    let forward := co*(v.z-v.y*slope)
    let vertical := co*(v.y+v.z*slope)
    (⟨(x-1000*anchor.x).toInt64.toFloat/1000+(v.x*dz+forward*dx)/len,
      (c.height t-1000*anchor.y).toInt64.toFloat/1000+vertical,
      (z-1000*anchor.z).toInt64.toFloat/1000+(-v.x*dx+forward*dz)/len⟩ : Vec3)
  let mut buf := box ByteArray.empty world ⟨-0.41,0.12,-0.46⟩ ⟨0.82,0.12,0.92⟩ (swatch 2)
  for x in [(-0.44:Float),0.36] do
    buf := box buf world ⟨x,0.22,-0.48⟩ ⟨0.08,0.36,0.96⟩ (tile .stone .left)
  for z in [(-0.48:Float),0.40] do
    buf := box buf world ⟨-0.36,0.22,z⟩ ⟨0.72,0.36,0.08⟩ (tile .stone .left)
  for x in [(-0.43:Float),0.30] do
    for z in [(-0.35:Float),0.20] do
      buf := box buf world ⟨x,0.042,z⟩ ⟨0.13,0.13,0.16⟩ (swatch 1)
  if c.cargo.isSome || c.engine.isSome then
    for (side,face) in [(Side.yp,Face.top),(.zn,.right),(.zp,.left),(.xn,.left),(.xp,.left)] do
      let (a,b,d,e) := corners ⟨-0.375,0.30,-0.375⟩ side 0.75 0.75 0.75
      buf := quad buf (world a) (world b) (world d) (world e) (tile (if c.engine.isSome then .furnace else .chest) face)
  return buf

end Voxel.RailMesh
