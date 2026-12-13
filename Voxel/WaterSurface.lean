import Voxel.World

namespace Voxel.WaterSurface

def corner (w : World) (x y z : Int) : Int := Id.run do
  let mut total : Int := 0
  let mut weight : Int := 0
  for dx in [-1,0] do
    for dz in [-1,0] do
      let p : Pos := ⟨x+dx,y,z+dz⟩
      let b := w.get p
      if b.isWater then
        if (w.get {p with y := y+1}).isWater then return 1000
        let k : Int := match b with | .water | .flowing _ true => 10 | _ => 1
        total := total+k*b.waterHeight
        weight := weight+k
      else if b == .air then weight := weight+1
  return total / max 1 weight

end Voxel.WaterSurface
