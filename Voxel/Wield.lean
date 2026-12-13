import Voxel.Avatar

namespace Voxel.Wield
open Geometry

inductive Kind where | arm | block | sprite deriving Inhabited, BEq

private def normalIndex : Side → Float
  | .xp => 0 | .xn => 1 | .yp => 2 | .yn => 3 | .zp => 4 | .zn => 5

private def cube (base : Vec3) (w h d : Float) (tex : Side → RectUV) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
    let (a,b,c,e) := corners base side w h d
    out := quad out a b c e (tex side) (normalIndex side)
  return out

private def arm : ByteArray := Id.run do

  let mut out := ByteArray.empty
  let face := fun (buf : ByteArray) (side : Side) (a b c d : Vec3) (u v w h : Float) =>
    let unit := fun (p : Vec3) => (⟨p.x/16,p.y/16,p.z/16⟩ : Vec3)
    let uv : RectUV := ⟨(u+w-0.1)/256,(64+v+0.1)/256,(u+0.1)/256,(64+v+h-0.1)/256⟩
    quad buf (unit a) (unit b) (unit c) (unit d) uv (normalIndex side)
  out := face out .xp ⟨1,-2,2⟩ ⟨1,-2,-2⟩ ⟨1,10,-2⟩ ⟨1,10,2⟩ 48 20 4 12
  out := face out .xn ⟨-3,-2,-2⟩ ⟨-3,-2,2⟩ ⟨-3,10,2⟩ ⟨-3,10,-2⟩ 40 20 4 12
  out := face out .yn ⟨1,-2,2⟩ ⟨-3,-2,2⟩ ⟨-3,-2,-2⟩ ⟨1,-2,-2⟩ 44 16 4 4
  out := face out .yp ⟨1,10,-2⟩ ⟨-3,10,-2⟩ ⟨-3,10,2⟩ ⟨1,10,2⟩ 48 16 4 4
  out := face out .zn ⟨1,-2,-2⟩ ⟨-3,-2,-2⟩ ⟨-3,10,-2⟩ ⟨1,10,-2⟩ 44 20 4 12
  return face out .zp ⟨-3,-2,2⟩ ⟨1,-2,2⟩ ⟨1,10,2⟩ ⟨-3,10,2⟩ 52 20 4 12

private def spriteMesh (model : SpriteModel) : ByteArray := Id.run do
  let place := fun (p : Vec3) => (⟨1-p.x/16,p.y/16,(p.z-1)/16⟩ : Vec3)
  let mut out := ByteArray.empty
  for f in model do
    let a := place f.a; let b := place f.b; let c := place f.c
    let nx := (b.y-a.y)*(c.z-a.z)-(b.z-a.z)*(c.y-a.y)
    let ny := (b.z-a.z)*(c.x-a.x)-(b.x-a.x)*(c.z-a.z)
    let nz := (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x)
    let side := if nx > 0 then Side.xp else if nx < 0 then .xn else if ny > 0 then .yp
      else if ny < 0 then .yn else if nz > 0 then .zp else .zn
    out := quad out a b c (place f.d) f.uv (normalIndex side)
  return out

private def blockFace (b : Block) (side : Side) : RectUV := Id.run do
  let face := match b with
    | .dispenser | .wood | .spruceWood | .birchWood | .workbench | .chest | .furnace | .grass | .farmland | .sandstone =>
      match side with | .yp | .yn => Face.top | .xp | .xn => .left | _ => .right
    | _ => .top
  let uv := if side == .yn then bottomTile b
    else tile b face

  return ⟨uv.u₀-0.5/256,uv.v₀-0.5/256,uv.u₁+0.49/256,uv.v₁+0.49/256⟩

def mesh (block : Option Block) (sprite : Option SpriteModel) : ByteArray :=
  if let some b := block then
    cube ⟨-0.5,-0.5,-0.5⟩ 1 1 1 (blockFace b)
  else if let some model := sprite then spriteMesh model else arm

private def translate (x y z : Float) : Mat4 :=
  #[1,0,0,x,0,1,0,y,0,0,1,z,0,0,0,1]

private def scale (s : Float) : Mat4 := #[s,0,0,0,0,s,0,0,0,0,s,0,0,0,0,1]

private def rotate (axis : Axis) (degrees : Float) : Mat4 :=
  let radians := degrees*0.017453292519943295
  let c := radians.cos; let s := radians.sin
  match axis with
  | .x => #[1,0,0,0,0,c,-s,0,0,s,c,0,0,0,0,1]
  | .y => #[c,0,s,0,0,1,0,0,-s,0,c,0,0,0,0,1]
  | .z => #[c,-s,0,0,s,c,0,0,0,0,1,0,0,0,0,1]

def modelview (kind : Kind) (phase equip : Float) (rod := false) : Mat4 :=
  let pi := 3.141592653589793
  let root := phase.sqrt*pi
  let across := root.sin
  let bounce := (2*root).sin
  let down := (phase*pi).sin
  let twist := (phase*phase*pi).sin
  let ops := if kind == .arm then [
      translate (-0.3*across) (0.4*bounce) (-0.4*down),
      translate 0.64 (-0.60-(1-equip)*0.6) (-0.72),rotate .y 45,
      rotate .y (70*across),rotate .z (-20*twist),
      translate (-1) 3.6 3.5,rotate .z 120,rotate .x 200,rotate .y (-135),translate 5.6 0 0,
      translate (-5/16) (2/16) 0,rotate .z (0.1*180/pi)]
    else [
      translate (-0.4*across) (0.2*bounce) (-0.2*down),
      translate 0.56 (-0.52-(1-equip)*0.6) (-0.72),rotate .y 45,
      rotate .y (-20*twist),rotate .z (-20*across),rotate .x (-80*across),scale 0.4] ++
      (if rod then [rotate .y 180] else []) ++
      (if kind == .sprite then [translate 0 (-0.3) 0,scale 1.5,rotate .y 50,
          rotate .z 335,translate (-0.9375) (-0.0625) 0] else [])
  ops.foldl mul4 (scale 1)

def rodTip (eye : Vec3) (axes : Mat4) (phase equip focal : Float) : Vec3 :=
  let model := modelview .sprite phase equip true
  let coord := fun (r : Nat) => model[r]!*(1-14.5/16)+model[r+1]!*(14.5/16)+model[r+3]!
  let ratio := 1/((35*0.017453292519943295 : Float).tan*focal)
  cameraOffset axes eye (coord 0*ratio) (coord 4*ratio) (-(coord 8))

def frame (aspect phase exposure : Float) (kind : Kind := .sprite) (equip : Float := 1)
    (yaw pitch : Float := 0) (rod := false) : ByteArray := Id.run do
  let glToCamera : Mat4 := #[-1,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,1]
  let projection := mvp ⟨0,0,0⟩ 0 0 aspect 0 (1/(35*0.017453292519943295 : Float).tan)
  let model := modelview kind phase equip rod
  let mut out := matrixBytes (mul4 projection (mul4 glToCamera model))

  let lit := mul4 (rotate .y (-yaw)) (mul4 (rotate .x pitch) model)
  for axis in [:3] do
    for face in [(1 : Float),-1] do

      let nx := if axis != 0 then 0 else if kind == .sprite then -1 else face
      let spill := if kind == .sprite then -1/127 else 0
      let ny := if axis == 0 then spill else if axis == 1 then face else 0
      let nz := if axis == 2 then face else if axis == 0 || face < 0 then spill else 0
      let dot := fun row => lit[row]!*nx+lit[row+1]!*ny+lit[row+2]!*nz
      let x := dot 0; let y := dot 4; let z := dot 8
      let len := (x*x+y*y+z*z).sqrt*(1.53 : Float).sqrt
      let a := max 0 ((0.2*x+y-0.7*z)/len)
      let b := max 0 ((-0.2*x+y+0.7*z)/len)
      out := floatLE out (exposure*(min 1 (0.4+0.6*(a+b))))
  return out

structure Equip where
  item : String := ""
  level : Float := 0
  previous : Float := 0
  deriving Inhabited

def Equip.tick (e : Equip) (chosen : String) : Equip :=
  let target := if e.item == chosen then 1.0 else 0.0
  let next := e.level + max (-0.4) (min 0.4 (target-e.level))
  ⟨if next < 0.1 then chosen else e.item, next, e.level⟩

end Voxel.Wield
