import Voxel.Geometry
import Voxel.ArmourArt

namespace Voxel.Avatar
open Geometry

def boxFace (ox oy w h d : Nat) (side : Side) (mirror : Bool)
    (inset : Float := 0.5) : RectUV :=
  let side := if !mirror then side else match side with
    | .xp => .xn | .xn => .xp | other => other
  let (x,y,width,height) := match side with
    | .xp => (ox+d+w,oy+d,d,h)
    | .xn => (ox,oy+d,d,h)
    | .yp => (ox+d,oy,w,d)
    | .yn => (ox+d+w,oy,w,d)
    | .zp => (ox+d,oy+d,w,h)
    | .zn => (ox+2*d+w,oy+d,w,h)
  let u₀ := (x.toFloat+inset)/256
  let u₁ := ((x+width).toFloat-inset)/256
  ⟨if mirror then u₁ else u₀,(y.toFloat+inset)/256,
   if mirror then u₀ else u₁,((y+height).toFloat-inset)/256⟩

def skinFace (ox oy w h d : Nat) (side : Side) (mirror : Bool) : RectUV :=
  boxFace ox (64+oy) w h d side mirror

private def bodyPart (exposure : Float) (buf : ByteArray) (world : Vec3 → Vec3) (pivot : Vec3) (tilt : Float)
    (ox oy w h d : Nat) (head mirror : Bool) (inflate : Float := 0) (sheetX : Nat := 0) (sheetY : Nat := 64) (inset : Float := 0.5) : ByteArray := Id.run do
  let cw := w.toFloat*0.055; let ch := h.toFloat*0.055; let cd := d.toFloat*0.055
  let base : Vec3 := ⟨-cw/2-inflate,(if head then 0 else -ch)-inflate,-cd/2-inflate⟩
  let ct := tilt.cos; let st := tilt.sin
  let transform := fun (v : Vec3) => world ⟨pivot.x+v.x,pivot.y+ct*v.y-st*v.z,pivot.z+st*v.y+ct*v.z⟩
  let mut out := buf
  for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
    let (a,b,c,d') := corners base side (cw+2*inflate) (ch+2*inflate) (cd+2*inflate)
    let light := if side == .yn then 0.66 else if side == .xn || side == .xp then 0.88 else 1
    out := quad out (transform a) (transform b) (transform c) (transform d') (boxFace (sheetX+ox) (sheetY+oy) w h d side mirror inset) (light*exposure)
  return out

private def handAt (world : Vec3 → Vec3) (arm : Float) (v : Vec3) : Vec3 :=
  world ⟨-0.33+v.x,1.32+arm.cos*(v.y-0.58)-arm.sin*(v.z+0.14),
                    arm.sin*(v.y-0.58)+arm.cos*(v.z+0.14)⟩

private def spriteAt (hand : Vec3 → Vec3) (p : Vec3) : Vec3 :=
  let forward := (p.x-3)*0.030+(p.y-3)*0.012
  let depth := (p.z-0.5)*0.032
  hand ⟨0.84*depth-0.54*forward,(p.y-3)*0.030-(p.x-3)*0.012,0.84*forward+0.54*depth⟩

def rodTip (feet : Vec3) (yaw stride swing : Float) (sneak : Bool) : Vec3 :=
  let a := yaw*0.017453292519943295
  let arm := -0.10-stride-1.35*swing+(if sneak then 0.4 else 0)
  spriteAt (handAt (orientBody feet a.cos a.sin 1 0) arm) ⟨14,14,0.5⟩

def mesh (feet : Vec3) (yaw pitch stride swing : Float) (block : Option Block) (sprite : Option SpriteModel) (seated : Bool := false) (headYaw : Float := 0) (deathRoll : Float := 0) (exposure : Float := 1)
    (armour : Array Crafting.Stack := #[]) (sneak : Bool := false) : ByteArray := Id.run do
  let a := yaw*0.017453292519943295
  let world := orientBody feet a.cos a.sin deathRoll.cos deathRoll.sin
  let armOffset := if sneak then 0.4 else 0
  let torsoTilt := if sneak then 0.5 else 0
  let legY := if sneak then 0.825 else 0.66
  let legZ := if sneak then -0.22 else 0
  let headY := if sneak then 1.265 else 1.32
  let arm := -0.10-stride-1.35*swing+armOffset
  let mut out := ByteArray.emptyWithCapacity 7400
  out := bodyPart exposure out world ⟨-0.11,legY,legZ⟩ (if seated then -1.33 else stride) 0 16 4 12 4 false false
  out := bodyPart exposure out world ⟨0.11,legY,legZ⟩ (if seated then -1.33 else -stride) 0 16 4 12 4 false true
  out := bodyPart exposure out world ⟨0,1.32,0⟩ torsoTilt 16 16 8 12 4 false false
  out := bodyPart exposure out world ⟨-0.33,1.32,0⟩ arm 40 16 4 12 4 false false
  out := bodyPart exposure out world ⟨0.33,1.32,0⟩ (stride+armOffset) 40 16 4 12 4 false true
  let turn := headYaw*0.017453292519943295
  let headWorld := fun (v : Vec3) => world ⟨turn.cos*v.x-turn.sin*v.z,v.y,turn.sin*v.x+turn.cos*v.z⟩
  let look := -pitch*0.017453292519943295
  out := bodyPart exposure out headWorld ⟨0,headY,0⟩ look 0 0 8 8 8 true false
  out := bodyPart exposure out headWorld ⟨0,1.32,0⟩ look 32 0 8 8 8 true false 0.012
  for piece in Armour.pieces do
    let some stack := armour[piece.index]? | continue
    if stack.count == 0 then continue
    let some (kind,material) := Armour.identify stack.name | continue
    if kind != piece then continue
    let (tx,ty) := ArmourArt.origin material piece
    let fat := 0.055*ArmourArt.inflate piece

    let part := fun buf transform pivot tilt ox oy w h d head mirror (extra : Float) =>
      bodyPart exposure buf transform pivot tilt ox oy w h d head mirror (fat+extra) tx ty 0.1
    match piece with
    | .helmet =>
      out := part out headWorld ⟨0,headY,0⟩ look 0 0 8 8 8 true false 0
      out := part out headWorld ⟨0,1.32,0⟩ look 32 0 8 8 8 true false (0.055*0.5)
    | .chestplate =>
      out := part out world ⟨0,1.32,0⟩ torsoTilt 16 16 8 12 4 false false 0
      out := part out world ⟨-0.33,1.32,0⟩ arm 40 16 4 12 4 false false 0
      out := part out world ⟨0.33,1.32,0⟩ (stride+armOffset) 40 16 4 12 4 false true 0
    | .leggings | .boots =>
      if piece == .leggings then
        out := part out world ⟨0,1.32,0⟩ torsoTilt 16 16 8 12 4 false false 0
      out := part out world ⟨-0.11,legY,legZ⟩ (if seated then -1.33 else stride) 0 16 4 12 4 false false 0
      out := part out world ⟨0.11,legY,legZ⟩ (if seated then -1.33 else -stride) 0 16 4 12 4 false true 0
  let hand := handAt world arm
  if let some b := block then
    for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
      let (a,b',c,d) := corners ⟨-0.095,-0.10,-0.04⟩ side 0.19 0.19 0.19
      let face := match side with | .yp | .yn => Face.top | .xp | .xn => .left | _ => .right
      out := quad out (hand a) (hand b') (hand c) (hand d) (if side == .yn then bottomTile b else tile b face) exposure
  else if let some model := sprite then

    out := drawSprite out model (spriteAt hand) exposure
  return out

structure View where
  eye : Vec3
  yaw : Float
  pitch : Float
  avatar : Bool

private def clearance (w : World) (anchor : Pos) (eye : Vec3) : Bool := Id.run do
  for dx in [-0.16,0.16] do
    for dy in [-0.16,0.16] do
      for dz in [-0.16,0.16] do
        let p : Pos := ⟨anchor.x+(eye.x+dx).floor.toInt64.toInt,anchor.y+(eye.y+dy).floor.toInt64.toInt,
                        anchor.z+(eye.z+dz).floor.toInt64.toInt⟩
        if !(w.get p).passable then return false
  return true

def camera (w : World) (anchor : Pos) (eye : Vec3) (yaw pitch : Float) (mode : Nat) : View := Id.run do
  if mode == 0 then return ⟨eye,yaw,pitch,false⟩
  let ya := yaw*0.017453292519943295; let pi := pitch*0.017453292519943295
  let sign : Float := if mode == 1 then -1 else 1
  let ray : Vec3 := ⟨-sign*ya.sin*pi.cos,sign*pi.sin,sign*ya.cos*pi.cos⟩
  let mut atEye := eye
  let mut distance := 0.0
  for step in [1:65] do
    let d := step.toFloat/16
    let candidate : Vec3 := ⟨eye.x+ray.x*d,eye.y+ray.y*d,eye.z+ray.z*d⟩
    if !clearance w anchor candidate then break
    atEye := candidate
    distance := d
  return ⟨atEye,if mode == 2 then yaw+180 else yaw,if mode == 2 then -pitch else pitch,distance > 0.55⟩

end Voxel.Avatar
