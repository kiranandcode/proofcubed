import Voxel.Geometry
import Voxel.Redstone

namespace Voxel.CircuitMesh
open Geometry Redstone

private def box (buf : ByteArray) (x y z w h d : Float) (color : Nat) : ByteArray := Id.run do
  let mut out := buf
  for face in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
    let (a,b,c,e) := corners ⟨x,y,z⟩ face w h d
    out := quad out a b c e (swatch color)
  return out

def mesh (c : Circuit) (anchor : Pos) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for (p,part) in c.parts do
    let offset :=  localPos p anchor
    if offset.x.natAbs > 64 || offset.z.natAbs > 64 || offset.y.natAbs > 48 then continue
    let origin := point offset
    let x := origin.x; let z := origin.z; let y := origin.y+1.012
    match part with
    | .wire =>
      let color := if c.power p > 0 then 7 else 8
      out := box out (x+0.36) y (z+0.36) 0.28 0.015 0.28 color
      for (dx,dz) in [(1,0),(-1,0),(0,1),(0,-1)] do
        if (c.at? ⟨p.x+dx,p.y,p.z+dz⟩).isSome then
          if dx != 0 then out := box out (x+(if dx > 0 then 0.54 else 0)) y (z+0.43) 0.46 0.014 0.14 color
          else out := box out (x+0.43) y (z+(if dz > 0 then 0.54 else 0)) 0.14 0.014 0.46 color
    | .lever on =>
      out := box out (x+0.28) y (z+0.23) 0.44 0.10 0.54 2
      out := box out (x+0.45) (y+0.10) (z+(if on then 0.48 else 0.39)) 0.1 0.21 0.12 3
      out := box out (x+0.44) (y+0.29) (z+(if on then 0.55 else 0.32)) 0.12 0.14 0.13 (if on then 7 else 8)
    | .plate kind deadline =>
      let material := if kind == .wood then Block.planks else Block.stone
      for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
        let (a,b,c,d) := corners ⟨x+0.0625,origin.y+1,z+0.0625⟩ side 0.875
          (if deadline.isSome then 0.03125 else 0.0625) 0.875
        out := quad out a b c d (tile material .top) (if side == .yp then 1 else 0.82)
    | .lamp =>
      out := box out (x+0.18) y (z+0.18) 0.64 0.08 0.64 1
      out := box out (x+0.23) (y+0.08) (z+0.23) 0.54 0.48 0.54 (if c.lit p then 10 else 2)
  return out

end Voxel.CircuitMesh
