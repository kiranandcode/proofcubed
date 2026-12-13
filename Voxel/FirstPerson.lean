import Voxel.Session
import Voxel.Render

namespace Voxel
namespace FirstPerson

private structure Ray where
  x : Int
  y : Int
  z : Int

private structure Camera where
  headingX : Int
  headingZ : Int
  cosPitch : Int
  sinPitch : Int

private def camera (yaw pitch : Int) : Camera :=
  let rad := fun (deg : Int) => deg.toInt64.toFloat * 0.017453292519943295
  let unit := fun (f : Float) => (f * 1024).round.toInt64.toInt
  let a := rad (yaw % 360)
  let b := rad (max (-85) (min 85 pitch))
  ⟨-unit a.sin, unit a.cos, unit b.cos, unit b.sin⟩

private def Camera.ray (basis : Camera) (u v : Int) : Ray :=
  let forward := basis.cosPitch - basis.sinPitch*v/1024
  ⟨(basis.headingX*forward - basis.headingZ*u)/1024,
   basis.sinPitch + basis.cosPitch*v/1024,
   (basis.headingZ*forward + basis.headingX*u)/1024⟩

private def volume (s : Session) : Array Block := Id.run do
  let mut blocks := Array.emptyWithCapacity (31*25*31)
  for iz in [0:31] do
    for iy in [0:25] do
      for ix in [0:31] do
        blocks := blocks.push (s.game.world.get
          ⟨s.player.x+ix-15, s.player.y+iy-10, s.player.z+iz-15⟩)
  return blocks

private def inWorld (s : Session) (p : Pos) : Pos :=
  ⟨s.player.x+p.x, s.player.y+p.y, s.player.z+p.z⟩

private def sample (blocks : Array Block) (p : Pos) : Block :=
  if p.x < -15 || p.x > 15 || p.y < -10 || p.y > 14 || p.z < -15 || p.z > 15 then .air
  else blocks[((p.z+15)*775 + (p.y+10)*31 + p.x+15).toNat]?.getD .air

private def texCoord (dir t : Int) : Int :=
  (512 + dir*t/1024)%1024

private def sky (r : Ray) : RGB := Id.run do
  let h := (min 1024 (max 0 r.y)).toNat

  if r.y > 128 then
    let u := (r.x*64/r.y+47)%92
    let v := (r.z*64/r.y+17)%79
    if (u < 21 && v < 10) || (u ≥ 9 && u < 33 && v ≥ 3 && v < 8) then
      return if v < 7 then rgb 237 241 229 else rgb 213 224 219
  return rgb (194-h*103/1024) (217-h*61/1024) (222+h*9/1024)

private def distanceFog (color : RGB) (distance : Int) : RGB :=
  let mist := (min 72 (max 0 ((distance - 6500)/130))).toNat
  let channel := fun (c : UInt8) (far : Nat) => (c.toNat*(100-mist)+far*mist)/100
  rgb (channel color.r 184) (channel color.g 205) (channel color.b 201)

private structure Hit where
  pos : Pos
  previous : Pos
  block : Block
  face : Face
  travel : Int
  component : Int

private inductive Select where | visible | solid | source deriving BEq

@[specialize] private def trace (get : Pos → Block) (r : Ray) (depth : Int)
    (start : Pos := ⟨0,1,0⟩) (fraction : Pos := ⟨512,512,512⟩) (unit : Int := 1024) (select : Select := .visible) : Option Hit := Id.run do
  let sx : Int := if r.x < 0 then -1 else 1
  let sy : Int := if r.y < 0 then -1 else 1
  let sz : Int := if r.z < 0 then -1 else 1
  let ax : Int := max 1 r.x.natAbs
  let ay : Int := max 1 r.y.natAbs
  let az : Int := max 1 r.z.natAbs
  let denominator := ax*ay*az
  let limit := depth*denominator*unit/1024
  let dx := unit*ay*az
  let dy := unit*ax*az
  let dz := unit*ax*ay
  let initial := fun (d offset scale : Int) =>
    if d == 0 then limit+1 else (if d < 0 then offset else unit-offset)*scale
  let mut tx := initial r.x fraction.x (ay*az)
  let mut ty := initial r.y fraction.y (ax*az)
  let mut tz := initial r.z fraction.z (ax*ay)
  let mut x := start.x
  let mut y := start.y
  let mut z := start.z
  if select == .source then
    let here := get start
    if here == .water then return some ⟨start,start,here,.top,0,1⟩
    if !here.passable then return none
  for _ in [0:64] do
    if min tx (min ty tz) > limit then return none
    let previous : Pos := ⟨x,y,z⟩
    let mut face := Face.left
    if tx ≤ ty && tx ≤ tz then
      x := x+sx
      tx := tx+dx
    else if ty ≤ tz then
      y := y+sy
      ty := ty+dy
      face := .top
    else
      z := z+sz
      tz := tz+dz
      face := .right
    let pos : Pos := ⟨x,y,z⟩
    let b := get pos
    if b != .air && (select == .visible || !b.isLiquid || (select == .source && (b == .water || b.isLavaSource))) then

      let (relative, offset, sign, component) := match face with
        | .left => (x-start.x, fraction.x, sx, ax)
        | .top => (y-start.y, fraction.y, sy, ay)
        | .right => (z-start.z, fraction.z, sz, az)
      let travel := if sign > 0 then relative*unit-offset else offset-(relative+1)*unit
      if let .snowLayer m := b then
        let ey := (start.y-y)*unit+fraction.y
        let top := unit*((m.val:Int)+1)/8
        if ey*component+r.y*travel > top*component then
          if r.y ≥ 0 then continue
          let drop := ey-top
          if drop*denominator > min tx (min ty tz)*ay then continue
          if select == .source then return none
          return some ⟨pos,{pos with y := y+1},b,.top,drop,ay⟩
      if select == .source && b != .water then return none
      return some ⟨pos, previous, b, face, travel, component⟩
  return none

private def pick (get : Pos → Block) (basis : Camera) (start : Pos := ⟨0,1,0⟩)
    (fraction : Pos := ⟨512,512,512⟩) (unit : Int := 1024)
    (select : Select := .solid) (reach := Sight.blockReach) : Option Hit := do
  let r := basis.ray 0 0

  let h ← trace get r ((reach : Int)+1) start fraction unit select
  let lengthSq := r.x*r.x + r.y*r.y + r.z*r.z
  let radius := (reach : Int)*unit

  if h.travel*h.travel*lengthSq < radius*radius*h.component*h.component then return h
  none

private def cast (blocks : Array Block) (r : Ray) : RGB := Id.run do
  let some h := trace (sample blocks) r 16 | return sky r
  let t := h.travel*1024 / h.component
  let u := if h.face == .left then texCoord r.z t else texCoord r.x t
  let v := if h.face == .top then texCoord r.z t else 1023-texCoord r.y t
  let color := blockTexel h.block h.face (u.toNat*12/1024) (v.toNat*12/1024)
  let color := if h.face == .top && r.y > 0 then shade color 59 else color
  return distanceFog color t

private def uv (x y ox oy ax ay bx by_ : Int) : Option (Nat × Nat) :=
  let det := ax*by_ - ay*bx
  let u := ((x-ox)*by_ - (y-oy)*bx)*1024/det
  let v := (ax*(y-oy) - ay*(x-ox))*1024/det
  if 0 ≤ u && u < 1024 && 0 ≤ v && v < 1024 then some (u.toNat,v.toNat) else none

private def hand (skin : ByteArray) (x y : Int) : Option RGB := do
  if x < 132 || y < 67 then none else
    if let some (u,v) := uv x y 136 79 17 (-7) 9 6 then
      return shade (skinTexel skin (44+u*4/1024) (28+v*4/1024)) 109
    if let some (u,v) := uv x y 153 72 9 6 41 51 then
      return shade (skinTexel skin (40+u*4/1024) (31-v*12/1024)) 73
    let (u,v) ← uv x y 145 85 17 (-7) 41 51
    return skinTexel skin (44+u*4/1024) (31-v*12/1024)

private def firstSolidColor (blocks : Array Block) (basis : Camera) (skin : ByteArray)
    (x y : Nat) : RGB := Id.run do

  let cross := fun (cx cy : Nat) =>
    (x == cx && cy-3 ≤ y && y ≤ cy+3) || (y == cy && cx-3 ≤ x && x ≤ cx+3)
  if cross 96 60 then return rgb 252 248 225
  if cross 97 61 then return rgb 62 57 51
  if let some color := hand skin x y then return color
  let r := basis.ray (((x:Int)-96)*10) ((60-(y:Int))*10)
  return cast blocks r

end FirstPerson

def crosshairHit (s : Session) (yaw pitch : Int) : Option (Pos × Pos) := do
  let worldPos := FirstPerson.inWorld s
  let h ← FirstPerson.pick (fun p => s.game.world.get (worldPos p)) (FirstPerson.camera yaw pitch)
  return (worldPos h.pos, worldPos h.previous)

def crosshairFrom (world : World) (eye : Int × Int × Int) (yaw pitch : Int) (reach := Sight.blockReach) : Option (Pos × Pos) := do
  let (x,y,z) := eye
  let p : Pos := ⟨x/1000,y/1000,z/1000⟩
  let sub : Pos := ⟨x%1000,y%1000,z%1000⟩
  let hit ← FirstPerson.pick world.get (FirstPerson.camera yaw pitch) p sub 1000 (reach := reach)
  return (hit.pos,hit.previous)

def bucketSourceFrom (w : World) (eye : Int × Int × Int) (yaw pitch : Int) : Option Pos := do
  let (x,y,z) := eye
  let p : Pos := ⟨x/1000,y/1000,z/1000⟩
  let f : Pos := ⟨x%1000,y%1000,z%1000⟩
  let hit ← FirstPerson.pick w.get (FirstPerson.camera yaw pitch) p f 1000 .source Sight.liquidReach
  return hit.pos

def boatTargetFrom (w : World) (eye : Int × Int × Int) (yaw pitch : Int) : Option Pos :=
  (bucketSourceFrom w eye yaw pitch).orElse fun _ => (crosshairFrom w eye yaw pitch Sight.liquidReach).map Prod.fst

def firstPersonView (s : Session) (skin : ByteArray) (yaw pitch : Int) : ByteArray := Id.run do
  let basis := FirstPerson.camera yaw pitch
  let blocks := FirstPerson.volume s
  let mut out := ByteArray.emptyWithCapacity (frameWidth*frameHeight*4)
  for y in [0:frameHeight/2] do
    let mut row := ByteArray.emptyWithCapacity (frameWidth*4)
    for x in [0:frameWidth/2] do
      let c := FirstPerson.firstSolidColor blocks basis skin x y
      let pushPixel := fun (b : ByteArray) => (((b.push c.r).push c.g).push c.b).push 255
      row := pushPixel (pushPixel row)
    out := (out ++ row) ++ row
  return out

def firstPersonFrame (s : Session) (skin : ByteArray) : ByteArray :=
  let yaw := match s.facing with | .south => 0 | .west => 90 | .north => 180 | .east => 270
  let pitch := if s.aim ≤ -1 then -63 else if s.aim == 0 then -45 else if s.aim == 1 then 0 else 45
  firstPersonView s skin yaw pitch

end Voxel
