import Voxel.Armour
import Voxel.Render

namespace Voxel.ArmourArt

def origin (m : Armour.Material) (p : Armour.Piece) : Nat × Nat :=
  let column := match m with | .leather => 0 | .iron => 1 | .gold => 2 | .diamond => 3
  (64*column, if p == .leggings then 288 else 256)

def inflate (p : Armour.Piece) : Float := if p == .leggings then 0.5 else 1

theorem origin_bounds (m : Armour.Material) (p : Armour.Piece) :
    (origin m p).1+64 ≤ 256 ∧ 256 ≤ (origin m p).2 ∧ (origin m p).2+32 ≤ 320 := by
  cases m <;> cases p <;> decide

private def fallback (column layer x y : Nat) : UInt8 × UInt8 × UInt8 × UInt8 := Id.run do
  let head := layer == 0 && x < 32 && y < 16 &&
    (y < 10 || x < 8 || x ≥ 16 || ((x == 8 || x == 15) && y ≤ 12))
  let torso := 16 ≤ x && x < 40 && 16 ≤ y && (if layer == 0 then y < 31 else y ≥ 28)
  let arm := layer == 0 && x ≥ 40 && 16 ≤ y && y < 25
  let leg := x < 16 && 16 ≤ y && (if layer == 0 then y ≥ 26 else y ≤ 29)
  if !(head || torso || arm || leg) then return (0,0,0,0)
  let base := match column with
    | 0 => rgb 148 97 61 | 1 => rgb 204 210 213 | 2 => rgb 247 210 65 | _ => rgb 80 222 215
  let lit := shade base (if (x+y)%7 == 0 then 84 else if y%8 == 0 then 94 else 100)
  return (lit.r,lit.g,lit.b,255)

def sheet : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (256*64*4)
  for y in [:64] do
    for x in [:256] do
      let (r,g,b,a) := fallback (x/64) (y/32) (x%64) (y%32)
      out := (((out.push r).push g).push b).push a
  return out

end Voxel.ArmourArt
