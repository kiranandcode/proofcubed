import Voxel.LightOpacity
import Voxel.Geometry
import Voxel.Torches

namespace Voxel.TorchLight
open Geometry Torches

private def width := 80
private def layers := 40

abbrev skyOpacity := Block.lightOpacity

private def materialCode (b : Block) : Nat := if b.isLava || b == .glowstone || b == .fire then 14 else skyOpacity b
private def opacityOfCode (code : Nat) : Nat := if code == 14 then 15 else code

def skyStep (source opacity : Nat) : Nat := source - max 1 opacity

theorem skyStep_decreases {source : Nat} (lit : source > 0) (opacity : Nat) :
    skyStep source opacity < source := by unfold skyStep; omega

theorem opaque_blocks_sky {source : Nat} (h : source ≤ 15) : skyStep source 15 = 0 := by
  unfold skyStep; omega

private abbrev halo := 14
private abbrev sx := width + 2*halo + 2
private abbrev sy := layers + 2*halo + 2

private def material (w : World) (origin : Pos) : ByteArray × Array Bool := Id.run do
  let mut data := ByteArray.emptyWithCapacity (sx*sy*sx)
  let roofed := w.generator.isNether
  let mut covered := Array.replicate (sx*sx) roofed
  let top := origin.y+(sy:Int)-2
  for z in [:sx] do
    for x in [:sx] do
      let wx := origin.x+x
      let wz := origin.z+z
      let base := w.baseColumn wx wz
      if !roofed && top < w.ceiling then
        for dy in [:(w.ceiling-top).toNat] do
          if skyOpacity (w.get ⟨wx,w.ceiling-(dy:Int),wz⟩) > 0 then
            covered := covered.set! (z*sx+x) true
            break
      let guardColumn := x == 0 || z == 0 || x+1 == sx || z+1 == sx
      for y in [:sy] do
        let wy := origin.y+y
        let opacity := if guardColumn || y == 0 || y+1 == sy then 15
          else if wy > w.ceiling then 0
          else if wy ≤ w.floorLevel || (w.generator == .legacy && wy ≤ -1) then 15
          else materialCode (base wy)
        data := data.push (16*opacity).toUInt8
  for (chunk,edits) in w.chunks do
    let cx := 16*chunk.1-origin.x; let cz := 16*chunk.2.2-origin.z
    let cy := 16*chunk.2.1-origin.y
    if cx+15 < 1 || cz+15 < 1 || cx ≥ sx-1 || cz ≥ sx-1 || cy+15 < 1 then continue
    for (offset,b) in edits do
      let x := cx+offset%16; let z := cz+offset/256
      let y := cy+offset/16%16
      if x < 1 || z < 1 || x ≥ sx-1 || z ≥ sx-1 || y < 1 then continue
      let col := z.toNat*sx+x.toNat
      if y < sy-1 then
        data := data.set! (col*sy+y.toNat) (16*materialCode b).toUInt8
      else if origin.y+y > w.ceiling && skyOpacity b > 0 then
        covered := covered.set! col true
  return (data,covered)

private def skyField (w : World) (origin : Pos) : ByteArray := Id.run do
  let (initial,covered) := material w origin
  let mut data := initial
  let mut roofs := Array.replicate (sx*sx) (sy-1)
  for z in [1:sx-1] do
    for x in [1:sx-1] do
      let col := z*sx+x
      if covered[col]! then continue
      let mut roof := 0
      for down in [:sy-2] do
        let y := sy-2-down
        let i := col*sy+y
        if data[i]! != 0 then roof := y; break
        data := data.set! i 15
      roofs := roofs.set! col roof
  let mut front : Array Nat := #[]
  for z in [1:sx-1] do
    for x in [1:sx-1] do
      let col := z*sx+x
      let roof := roofs[col]!
      let edge := min (min roofs[col-1]! roofs[col+1]!) (min roofs[col-sx]! roofs[col+sx]!)
      for y in [max 1 (min roof (edge+1)):min (sy-1) (roof+1)] do
        let i := col*sy+y
        let byte := data[i]!.toNat
        let light := skyStep 15 (opacityOfCode (byte/16))
        if light > 0 then
          data := data.set! i (byte+light).toUInt8
          front := front.push i
  for _ in [:halo-1] do
    if front.isEmpty then break
    let mut next : Array Nat := #[]
    for i in front do
      let fromLevel := data[i]!.toNat%16
      if fromLevel ≤ 1 then continue
      for j in #[i+1,i-1,i+sy,i-sy,i+sx*sy,i-sx*sy] do
        let byte := data[j]!.toNat
        let opacity := opacityOfCode (byte/16)
        let light := skyStep fromLevel opacity
        if light > byte%16 then
          data := data.set! j (16*opacity+light).toUInt8
          next := next.push j
    front := next
  return data

private def emissionField (material : ByteArray) : ByteArray := Id.run do
  let mut front : Array Nat := #[]
  let mut light := ByteArray.empty
  for i in [:material.size] do
    if material[i]!.toNat / 16 == 14 then
      if light.isEmpty then light := ⟨Array.replicate material.size 0⟩
      light := light.set! i 15

      if [i+1,i-1,i+sy,i-sy,i+sx*sy,i-sx*sy].any (fun j => material[j]!.toNat/16 < 14) then
        front := front.push i
  for _ in [:14] do
    if front.isEmpty then break
    let mut wave := #[]
    for i in front do
      for j in #[i+1,i-1,i+sy,i-sy,i+sx*sy,i-sx*sy] do
        let n := skyStep light[i]!.toNat (material[j]!.toNat/16)
        if light[j]!.toNat < n then
          light := light.set! j n.toUInt8
          wave := wave.push j
    front := wave
  return light

def volume (w : World) (anchor : Pos) (fixtures : Array Torch) : ByteArray := Id.run do
  let relevant := fixtures.filter fun t =>
    let p := t.cell
    (p.x ≥ anchor.x-45 && p.x ≤ anchor.x+60 && p.z ≥ anchor.z-45 && p.z ≤ anchor.z+60 &&
     p.y ≥ anchor.y-29 && p.y ≤ anchor.y+36)
  let sources := (relevant.map (·.cell)).toList
  let field := flood w sources
  let origin := Pos.mk (anchor.x-32-halo-1) (anchor.y-16-halo-1) (anchor.z-32-halo-1)
  let sky := skyField w origin
  let emission := emissionField sky
  let mut pixels := ByteArray.emptyWithCapacity (width*layers*width)
  for z in [:width] do
    for y in [:layers] do
      for x in [:width] do
        let i := ((z+halo+1)*sx+x+halo+1)*sy+y+halo+1
        let blockLight := if sources.isEmpty then 0 else
          field.level ⟨anchor.x+x-32,anchor.y+y-16,anchor.z+z-32⟩
        pixels := pixels.push (16*(sky[i]!.toNat%16)+max blockLight ((emission[i]?.getD 0).toNat)).toUInt8
  return pixels

def fieldIndex (x y z : Nat) := (z*40+y)*80+x

def texel (x y z : Nat) : Nat × Nat :=
  let i := fieldIndex x y z
  (i%256,i/256)

theorem texel_layout {x y z : Nat} (hx : x < 80) (hy : y < 40) (hz : z < 80) :
    (texel x y z).1 < 256 ∧ (texel x y z).2 < 1000 ∧
    (texel x y z).2*256+(texel x y z).1 = fieldIndex x y z := by
  simp only [texel,fieldIndex]
  omega

def sample (field : ByteArray) (anchor : Pos) (eye : Int × Int × Int) : Float × Float :=
  let (mx,my,mz) := eye
  let x := mx/1000-anchor.x+32
  let y := my/1000-anchor.y+16
  let z := mz/1000-anchor.z+32
  if x < 0 || x ≥ width || y < 0 || y ≥ layers || z < 0 || z ≥ width then (1,0)
  else
    let packed := field[fieldIndex x.toNat y.toNat z.toNat]!.toNat
    ((packed/16).toFloat/15,(packed%16).toFloat/14)

def mesh (fixtures : Array Torch) (anchor : Pos) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let (tx,ty) := ItemArt.position 36
  for t in fixtures do
    if (t.cell.x-anchor.x).natAbs > 48 || (t.cell.z-anchor.z).natAbs > 48 || (t.cell.y-anchor.y).natAbs > 30 then continue
    let pointAt := fun n =>
      let (x,y,z) := t.point n
      (⟨(x-1000*anchor.x).toInt64.toFloat/1000,(y-1000*anchor.y).toInt64.toFloat/1000,
        (z-1000*anchor.z).toInt64.toFloat/1000⟩ : Vec3)
    for (lo,hi,wide,uv) in [(0,6,0.0625,region (tx+7) (ty+7) 2 7),
                             (6,8,0.075,region (tx+7) (ty+5) 2 2)] do
      let a := pointAt lo; let b := pointAt hi
      for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
        let project := fun (v : Vec3) =>
          (⟨a.x+v.x+(b.x-a.x)*v.y,a.y+(b.y-a.y)*v.y,a.z+v.z+(b.z-a.z)*v.y⟩ : Vec3)
        let (a,b,c,d) := corners ⟨-wide,0,-wide⟩ side (2*wide) 1 (2*wide)
        let face := if lo == 6 && side == .yp then swatch 11 else uv
        out := quad out (project a) (project b) (project c) (project d) face (if lo == 6 then 1.15 else 0.9)
  return out

end Voxel.TorchLight
