import Voxel.Geometry

namespace Voxel.Clouds
open Geometry

def index (x z : Int) : Nat := (z % 256).toNat * 256 + (x % 256).toNat

theorem repeats (x z : Int) : index (x+256) z = index x z ∧ index x (z+256) = index x z := by
  simp [index]

def filled (x z : Int) : Bool := Id.run do
  for dx in [-1,0,1] do
    for dz in [-1,0,1] do
      let gx := x/12+dx
      let gz := z/12+dz
      let h := ((gx*374761393+gz*668265263) % 2147483647).toNat
      let h := (h ^^^ (h/8192))*1274126177
      let u := (x-(12*gx+Int.ofNat (h%10))).natAbs
      let v := (z-(12*gz+Int.ofNat (h/16%10))).natAbs
      if u ≤ 3+h/256%3 && v ≤ 1+h/1024%3 && u+v ≤ 4+h/64%3 then return true
  return false

def eye (anchor : Pos) (p : Vec3) (steps fractionMillis : Nat) : Vec3 :=
  let tick := ((steps.toFloat*20+fractionMillis.toFloat)/50).toFloat32
  let drift := (tick*(0.03 : Float32)).toFloat
  ⟨anchor.x.toInt64.toFloat+p.x + drift,
   anchor.y.toInt64.toFloat+p.y, anchor.z.toInt64.toFloat+p.z + 12*(0.33 : Float32).toFloat⟩

def meshCenter (p : Vec3) : Int × Int :=
  ((p.x/96).floor.toInt64.toInt*8,(p.z/96).floor.toInt64.toInt*8)

private def face (out : ByteArray) (p : Vec3) (side : Side) (width : Float := 12) : ByteArray :=
  let (a,b,c,d) := corners p side width 4 12
  let shade := match side with
    | .yp => 1.0 | .yn => 0.7 | .xp | .xn => 0.9 | .zp | .zn => 0.8
  quad out a b c d (swatch 31) shade

def mesh (center : Int × Int) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for iz in [0:64] do
    let z := center.2+iz-28
    let mut run := 0
    for ix in [0:65] do
      let x := center.1+ix-28
      let pos : Vec3 := ⟨(x-center.1).toInt64.toFloat*12,108.33,(z-center.2).toInt64.toFloat*12⟩
      if ix < 64 && filled x z then
        run := run+1
        if !filled (x-1) z then out := face out pos .xn
        if !filled (x+1) z then out := face out pos .xp
        if !filled x (z-1) then out := face out pos .zn
        if !filled x (z+1) then out := face out pos .zp
      else if run > 0 then
        let span := run.toFloat*12
        let start := {pos with x := pos.x-span}
        out := face (face out start .yp span) start .yn span
        run := 0
  return out

def frame (p : Vec3) (center : Int × Int) (yaw pitch aspect roll : Float) (l : Daylight.Light) (focal : Float := Geometry.defaultFocal) (hurtHeading : Float := 0) : ByteArray :=
  let origin := {p with x := p.x-center.1.toInt64.toFloat*12, z := p.z-center.2.toInt64.toFloat*12}
  let buf := matrixBytes (mvp origin yaw pitch aspect roll focal hurtHeading)
  let day := min 1 (max 0 (l.sunY*2+0.5))
  let rg := day*0.9+0.1
  floatLE (floatLE (floatLE buf rg) rg) (day*0.85+0.15)

end Voxel.Clouds
