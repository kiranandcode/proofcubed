import Voxel.Geometry
import Voxel.Boats

namespace Voxel.BoatMesh
open Geometry

def mesh (b : Boats.Hull) (anchor : Pos) : ByteArray := Id.run do
  let origin := fun (v a : Int) => (v-1000*a).toInt64.toFloat/1000
  let x := origin b.x anchor.x; let y := origin b.y anchor.y; let z := origin b.z anchor.z
  let a := b.yaw.toInt64.toFloat*0.017453292519943295
  let co := a.cos; let si := a.sin
  let transform := fun (v : Vec3) => (⟨x+co*v.x-si*v.z,y+v.y,z+si*v.x+co*v.z⟩ : Vec3)
  let board := fun (buf : ByteArray) (base size : Vec3) (tiltX tiltZ : Float) (dark : Float) => Id.run do
    let mut out := buf
    for side in [Side.xn,.xp,.yn,.yp,.zn,.zp] do
      let (a,b,c,d) := corners ⟨0,0,0⟩ side size.x size.y size.z
      let point := fun (v : Vec3) => transform ⟨base.x+v.x+v.y*tiltX,base.y+v.y,base.z+v.z+v.y*tiltZ⟩
      let light := (if side == .yp then 1 else if side == .xn || side == .xp then 0.78 else 0.87)*dark
      out := quad out (point a) (point b) (point c) (point d) (tile .planks .top) light
    return out
  let mut out := ByteArray.emptyWithCapacity 5300
  out := board out ⟨-0.38,0.05,-0.61⟩ ⟨0.76,0.15,1.22⟩ 0 0 0.79
  out := board out ⟨-0.40,0.12,-0.66⟩ ⟨0.085,0.40,1.32⟩ (-0.22) 0 1
  out := board out ⟨0.315,0.12,-0.66⟩ ⟨0.085,0.40,1.32⟩ 0.22 0 1
  out := board out ⟨-0.44,0.12,-0.68⟩ ⟨0.88,0.40,0.09⟩ 0 (-0.22) 0.93
  out := board out ⟨-0.44,0.12,0.59⟩ ⟨0.88,0.40,0.09⟩ 0 0.22 0.93
  return board out ⟨-0.38,0.35,-0.20⟩ ⟨0.76,0.08,0.18⟩ 0 0 0.87

end Voxel.BoatMesh
