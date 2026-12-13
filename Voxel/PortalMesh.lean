import Voxel.Portals
import Voxel.Geometry

namespace Voxel.PortalMesh
open Geometry

def mesh (s : Session) (anchor : Pos) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for f in s.portals do
    let localCell := localPos f.base anchor
    if localCell.x.natAbs > 42 || localCell.z.natAbs > 42 || localCell.y.natAbs > 40 then continue
    let p := point localCell
    let corner := fun (u v : Nat) =>
      let w := u.toFloat/8
      let h := v.toFloat/8
      if f.alongX then (⟨p.x+w,p.y+h,p.z+0.5⟩ : Vec3) else ⟨p.x+0.5,p.y+h,p.z+w⟩
    let time := (s.worldTime%1000).toFloat/16
    for v in [:24] do for u in [:16] do
      let x := u.toFloat/2
      let y := v.toFloat/3
      let wave := Float.sin (x+Float.sin (y+time)) + Float.cos (y-time+Float.sin x)
      let uv := swatch (23+min 4 ((wave+2)*1.24).toUInt64.toNat)
      let a := corner u v
      let b := corner (u+1) v
      let c := corner (u+1) (v+1)
      let d := corner u (v+1)
      out := quad out a b c d uv
  return out

end Voxel.PortalMesh
