import Voxel.Chests
import Voxel.DeathPose
import Voxel.Arrows
import Voxel.ItemArt
import Voxel.Daylight
import Voxel.WaterSurface
import Voxel.Physics

namespace Voxel.Geometry

structure Vec3 where
  x : Float
  y : Float
  z : Float
  deriving Inhabited

def Vec3.lerp (a b : Vec3) (t : Float) : Vec3 :=
  ⟨a.x+(b.x-a.x)*t, a.y+(b.y-a.y)*t, a.z+(b.z-a.z)*t⟩

def point (p : Pos) : Vec3 := ⟨p.x.toInt64.toFloat,p.y.toInt64.toFloat,p.z.toInt64.toFloat⟩
def localPos (p anchor : Pos) : Pos := ⟨p.x-anchor.x,p.y-anchor.y,p.z-anchor.z⟩

def sceneAnchor (p : Pos) : Pos := ⟨p.x/16*16,p.y/16*16,p.z/16*16⟩

@[inline] def floatLE (bs : ByteArray) (v : Float) : ByteArray :=
  let n := v.toFloat32.toBits
  (((bs.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8

structure RectUV where
  u₀ : Float
  v₀ : Float
  u₁ : Float
  v₁ : Float
  deriving Inhabited

def region (x y width height : Nat) : RectUV :=
  ⟨(x.toFloat+0.5)/256, (y.toFloat+0.5)/256,
   ((x+width).toFloat-0.5)/256, ((y+height).toFloat-0.5)/256⟩

def bandRow : Nat := ItemArt.bandRow

def bandBlocks : Array Block := #[.sand, .sandstone, .glass, .bricks, .clay, .wool, .ice, .dispenser, .lapisOre, .spruceWood, .birchWood, .spruceLeaves, .birchLeaves] ++ Flora.all.toArray.map Block.flora ++ #[.snowLayer 0, .fire]

def tile (b : Block) (face : Face) : RectUV :=
  let row := match face with | .top => 0 | .left => 1 | .right => 2
  let i := blockTextureIndex b
  if i ≥ 30 then region (16*((i-30)%16)) (bandRow+48*((i-30)/16)+16*row) 16 16
  else if b == .workbench then region (208+16*row) 176 16 16
  else if i ≥ 28 then region (224+(i-28)*16) 32 16 16
  else if i ≥ 26 then region (224+(i-26)*16) 208 16 16
  else if i ≥ 22 then region (192+(i-22)*16) 192 16 16
  else if i ≥ 19 then region (192+(i-19)*16) 240 16 16
  else if b == .cobble then region 128 176 16 16
  else if b == .diamondOre then region 144 176 16 16
  else if b == .goldOre then region 192 176 16 16
  else if b == .redstoneOre then region 160 (row*16) 16 16
  else if b == .farmland then region 176 (row*16) 16 16
  else if i < 10 then region (i*16) (row*16) 16 16
  else region (208+(i-10)*16) (48+row*16) 16 16

def bottomTile (b : Block) : RectUV :=
  if b == .sandstone then region 240 (bandRow+80) 16 16
  else tile (if b == .grass || b == .farmland then .dirt else b) .top

def swatch (n : Nat) : RectUV := region (192+n) 112 1 1

def glyphUV (c : Char) : RectUV :=
  let n := c.toUpper.toNat - 32
  region ((n%32)*6) (96+(n/32)*8) 5 7

def glyphRows : Char → List Nat
  | 'A' => [14,17,17,31,17,17,17] | 'B' => [30,17,17,30,17,17,30]
  | 'C' => [14,17,16,16,16,17,14] | 'D' => [30,17,17,17,17,17,30]
  | 'E' => [31,16,16,30,16,16,31] | 'F' => [31,16,16,30,16,16,16]
  | 'G' => [14,17,16,23,17,17,15] | 'H' => [17,17,17,31,17,17,17]
  | 'I' => [14,4,4,4,4,4,14] | 'J' => [7,2,2,2,18,18,12]
  | 'K' => [17,18,20,24,20,18,17] | 'L' => [16,16,16,16,16,16,31]
  | 'M' => [17,27,21,21,17,17,17] | 'N' => [17,25,21,19,17,17,17]
  | 'O' => [14,17,17,17,17,17,14] | 'P' => [30,17,17,30,16,16,16]
  | 'Q' => [14,17,17,17,21,18,13] | 'R' => [30,17,17,30,20,18,17]
  | 'S' => [15,16,16,14,1,1,30] | 'T' => [31,4,4,4,4,4,4]
  | 'U' => [17,17,17,17,17,17,14] | 'V' => [17,17,17,17,17,10,4]
  | 'W' => [17,17,17,21,21,21,10] | 'X' => [17,17,10,4,10,17,17]
  | 'Y' => [17,17,10,4,4,4,4] | 'Z' => [31,1,2,4,8,16,31]
  | '0' => [14,17,19,21,25,17,14] | '1' => [4,12,4,4,4,4,14]
  | '2' => [14,17,1,2,4,8,31] | '3' => [30,1,1,14,1,1,30]
  | '4' => [2,6,10,18,31,2,2] | '5' => [31,16,16,30,1,1,30]
  | '6' => [14,16,16,30,17,17,14] | '7' => [31,1,2,4,8,8,8]
  | '8' => [14,17,17,14,17,17,14] | '9' => [14,17,17,15,1,1,14]
  | '-' => [0,0,0,31,0,0,0] | '+' => [0,4,4,31,4,4,0]
  | '/' => [1,1,2,4,8,16,16] | '.' => [0,0,0,0,0,12,12]
  | ':' => [0,12,12,0,12,12,0] | _ => []

private def palette : Array RGB := #[rgb 255 255 255, rgb 32 39 35, rgb 79 87 74,
  rgb 240 215 150, rgb 182 205 152, rgb 11 18 18, rgb 233 241 241, rgb 213 49 53, rgb 103 37 43, rgb 246 137 128, rgb 255 228 153, rgb 255 248 205, rgb 203 214 232, rgb 81 176 222, rgb 193 238 249, rgb 27 95 162, rgb 241 120 39, rgb 198 198 198, rgb 139 139 139, rgb 55 55 55, rgb 21 21 24, rgb 126 136 176, rgb 255 255 0, rgb 75 15 121, rgb 119 28 174, rgb 151 48 208, rgb 185 83 224, rgb 211 117 235]

private def chestTiles := #[25,26,27,41,42,57,58]

private def chestUV (n : Nat) : RectUV :=
  region (64+16*(chestTiles.idxOf n)) 192 16 16

def cracksUV (stage : Nat) : RectUV :=
  let n := min 9 stage
  region (192+n%4*16) (n/4*16) 16 16

def itemSpriteUV (name : String) : Option RectUV :=
  (ItemArt.spriteIndex name).map fun i => let (x,y) := ItemArt.position i; region x y 16 16

def glyphAlpha (ch : Char) (u v : Nat) : UInt8 :=
  if u < 5 && v < 7 && (((glyphRows ch.toUpper)[v]?.getD 0) >>> (4-u)) % 2 == 1 then 255 else 0

def badgeAdvance (ch : Char) : Nat := Id.run do
  if ch == ' ' then return 4
  for i in [:8] do
    let u := 7-i
    if (List.range 8).any (fun v => glyphAlpha ch u v > 0) then return u+2
  return 6

private def badgeHeader (buf : ByteArray) : ByteArray := Id.run do
  let mut out := buf
  let mut x := 30
  for ch in "Milestone reached".toList do
    for v in [:8] do
      for u in [:8] do
        if glyphAlpha ch u v > 0 then
          let idx := 4*((7+v)*256+x+u)
          out := (((out.set! idx 255).set! (idx+1) 255).set! (idx+2) 0).set! (idx+3) 255
    x := x+badgeAdvance ch
  return out

def badgeSheet : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (256*32*4)
  for y in [:32] do
    for x in [:256] do
      let mut c := rgb 255 255 255
      let mut alpha : UInt8 := 255
      if x < 160 then
        let edge := min (min x (159-x)) (min y (31-y))
        c := if edge == 0 then rgb 15 15 15 else if edge < 3 then rgb 100 100 100 else rgb 35 34 34
      else if y < 16 && x < 192 then
        let book := x < 176
        let u := x%16
        c := if book then rgb 127 79 43 else rgb 218 216 196
        if !(if book then 2 ≤ u && u < 14 && 3 ≤ y && y < 14 && u+y > 8 && u+y < 24
             else 1 ≤ u && u < 15 && 1 ≤ y && y < 15 && 13 ≤ u+y && u+y < 17) then alpha := 0
      else alpha := 0
      out := (((out.push c.r).push c.g).push c.b).push alpha
  return badgeHeader out

def armourSlotUV (piece : Armour.Piece) : RectUV := region (64+16*piece.index) 208 16 16

def slotHighlightUV : RectUV := region 224 112 1 1

private def leafCoverage (u v : Nat) : UInt8 :=
  if (u*31+v*19+u*v)%17 < 3 then 0 else 255

private def plantTexel (plant : Flora) (u v : Nat) : RGB × UInt8 := Id.run do
  let stem := rgb 67 117 53
  let leaf := rgb 109 157 73
  let x := (u : Int)-8
  let y := (v : Int)-5
  let paint : Option RGB := match plant with
    | .dandelion | .rose =>
      if x*x+y*y ≤ 10 then some (if plant == .rose then rgb 193 57 72 else rgb 244 194 54)
      else if v ≥ 6 && (u == 8 || (u+v == 18 && v ≤ 12) || (u == v-2 && v ≥ 11 && v ≤ 14)) then some stem else none
    | .brownMushroom | .redMushroom =>
      if v ≥ 6 && v ≤ 11 && x*x+2*(y-6)*(y-6) ≤ 36 then
        some (if plant == .brownMushroom then rgb 165 116 73 else if (u*7+v)%9 < 2 then rgb 237 218 195 else rgb 193 68 56)
      else if v > 10 && x.natAbs < 2 then some (rgb 208 180 132) else none
    | .reeds =>
      if u%5 < 2 && v ≥ (u/5*3)%6 then some (if v%6 == 1 then stem else leaf) else none
    | .dryBush | .fern | .tallGrass =>
      if v ≥ (u*7)%13 && ((u+v/3)%5 ≤ 1 || (u+16-v/4)%7 == 2) then
        some (if plant == .dryBush then rgb 151 112 78 else if u%2 == 0 then leaf else stem)
      else none
    | _ => none
  return match paint with | some c => (c,255) | none => (stem,0)

def textureAtlas (skin pigSkin : ByteArray) : ByteArray := Id.run do
  let kinds := #[Block.air,.grass,.dirt,.stone,.wood,.leaves,.planks,.bedrock,.chest,.water]
  let mut out := ByteArray.emptyWithCapacity (256*256*4)
  for y in [0:256] do
    for x in [0:256] do
      let mut c := rgb 255 255 255
      let mut alpha : UInt8 := 255
      if x < kinds.size*16 && y < 48 then
        let face := if y < 16 then Face.top else if y < 32 then .left else .right
        let b := kinds[x/16]?.getD .air
        c := blockTexel b face (x%16*12/16) (y%16*12/16)
        if b.isWater then alpha := if face == .top then 142 else 150
        else if b.isLeaves then alpha := leafCoverage (x%16) (y%16)
      else if (x ≥ 208 && 48 ≤ y && y < 96) || (160 ≤ x && x < 192 && y < 48) then
        let b : Block := if y < 48 then (if x < 176 then .redstoneOre else .farmland) else if x < 224 then .ironOre else if x < 240 then .coalOre else .furnace
        let row := if y < 48 then y else y-48
        let face := if row < 16 then Face.top else if row < 32 then .left else .right
        c := blockTexel b face (x%16*12/16) (y%16*12/16)
      else if 192 ≤ x && x < 208 && 80 ≤ y && y < 96 then
        let u := x%16; let v := y%16
        c := if v > 10 && (u+v)%3 != 1 then rgb 255 219 64 else rgb 235 92 24
        alpha := if v ≥ 8+(u*7)%3 && v < 14 && u > 2 && u < 13 then 255 else 0
      else if 176 ≤ x && x < 192 && 128 ≤ y && y < 144 then
        let u := (x%16)/2; let v := (y%16)/2
        let edge := if v == 0 || v == 7 then 3 else if v < 3 || v > 5 then 2 else 1
        alpha := if edge ≤ u && u < 8-edge then 255 else 0
        c := if v < 3 then rgb 195 43 37 else if v < 6 then rgb 225 220 208 else rgb 43 44 43
      else if 192 ≤ x && x < 216 && 128 ≤ y && y < 144 then
        let i := if x ≥ 208 then 32 else 19+(x-192)/8+2*((y-128)/8)
        let u := x%8; let v := y%8
        let dx := (u : Int)-3; let dy := (v : Int)-3
        let r := dx*dx+dy*dy
        let visible := if i == 32 then (5 ≤ r && r ≤ 11) || (u == 2 && v == 2)
          else v == 6 && u == 3 || v == 5 && u == 2+(i%3)
        c := if i == 32 then rgb 165 219 255 else rgb 105 160 231
        alpha := if visible then 255 else 0
      else if let some i := ItemArt.atPixel x y then
        let sample := ItemArt.pixel (if i == 106 || i == 107 then 65 else i) (x%16) (y%16)
        c := sample.1
        alpha := sample.2
      else if x ≥ 224 && 32 ≤ y && y < 48 then
        let block := if x < 240 then Block.mossyCobble else .skeletonSpawner
        let u := x%16; let v := y%16
        c := blockTexel block .top (u*12/16) (v*12/16)
        alpha := if block.isSpawner && u%5 > 1 && v%5 > 1 then 0 else 255
      else if x ≥ 192 && y < 48 then
        let stage := (y/16)*4 + (x-192)/16
        let u := x%16; let v := y%16
        c := rgb 3 3 3
        let spine := if v < 7 then 4+v/2 else 6+(v-7)/3
        let centre := u == spine && v ≥ 5-min 5 stage && v ≤ 8+stage
        let fork := stage ≥ 2 && v ≥ 6 && v ≤ 6+stage && u+v/2 == 11
        let hair := stage ≥ 5 && u ≥ 7 && u ≤ 4+stage && v == 6+(u-7)/2
        let visible := centre || fork || hair
        alpha := if stage < 10 && visible then 255 else 0
      else if 64 ≤ x && x < 144 && 64 ≤ y && y < 96 then
        let part := (x-64)/16; let u := x%16; let v := y%16
        let leaf := if (u*5+v*3+u*v)%13 < 4 then rgb 100 127 76 else rgb 76 102 67
        c := if part < 2 then leaf else if part == 2 then rgb 53 86 80
          else if part == 3 && v > 5 then leaf else rgb 65 70 76
        if part == 0 && (v == 7 || v == 8) && ((2 ≤ u && u ≤ 5) || (10 ≤ u && u ≤ 13)) then
          c := rgb 241 214 120
        else if part == 0 && v == 12 && 5 ≤ u && u ≤ 10 then c := rgb 39 48 39
        else if (u*3+v*7)%11 == 1 then c := shade c 85
      else if x < 64 && 64 ≤ y && y < 96 then
        c := skinTexel skin x (y-64)
        if x ≥ 32 && y < 80 then
          alpha := if skin.size == 64*32*4 then skin.get! (((y-64)*64+x)*4+3) else 0
      else if 96 ≤ y && y < 128 && x < 192 then
        let ch := Char.ofNat (32 + (y-96)/8*32 + x/6)
        let bits := ((glyphRows ch)[(y-96)%8]?).getD 0
        if x%6 ≥ 5 || (bits >>> (4-x%6)) % 2 == 0 then alpha := 0
      else if 176 ≤ y && y < 192 && 208 ≤ x then
        let f := if x < 224 then Face.top else if x < 240 then .left else .right
        c := blockTexel .workbench f (x%16*12/16) (y%16*12/16)
      else if 176 ≤ y && y < 192 && 128 ≤ x && x < 160 then
        let b : Block := if x < 144 then .cobble else .diamondOre
        c := blockTexel b .top (x%16*12/16) (y%16*12/16)
      else if 176 ≤ y && y < 192 && 192 ≤ x && x < 208 then
        c := blockTexel .goldOre .top (x%16*12/16) (y%16*12/16)
      else if 176 ≤ y && y < 192 && x < 128 then
        let age := x/16
        let u := x%16; let v := y%16
        c := if age < 5 then rgb 75 (113+age*7) 35 else rgb 207 174 77
        alpha := if v/2 ≥ 6-min 6 age && (u/2%3 == 1 || (age ≥ 5 && v < 8 && u/2%3 == 2)) then 255 else 0
      else if 208 ≤ y && y < 224 && 64 ≤ x && x < 128 then
        let piece := (x-64)/16
        c := rgb 25 32 34
        alpha := (ItemArt.pixel (80+piece) (x%16) (y%16)).2
      else if 208 ≤ y && y < 224 && 192 ≤ x && x < 224 then
        let u := x%16; let v := y%16
        if x < 208 then
          c := rgb 92 147 55
          alpha := if v > 2 && (u+v/3)%4 == 1 && v ≥ (u*7)%14 then 255 else 0
        else c := shade (blockTexel .farmland .top (u*12/16) (v*12/16)) 55
      else if 64 ≤ x && x < 176 && 192 ≤ y && y < 208 then
        let tileIndex := chestTiles[(x-64)/16]!
        let front := [27,41,42].contains tileIndex
        c := blockTexel .chest (if tileIndex == 25 then .top else .left) (x%16*12/16) (y%16*12/16)
        if front && y%16 ≥ 6 && y%16 ≤ 9 &&
           ((tileIndex == 27 && x%16 ≥ 7 && x%16 ≤ 8) || (tileIndex == 41 && x%16 ≥ 15) || (tileIndex == 42 && x%16 == 0)) then
          c := rgb 188 185 171
      else if 192 ≤ y && y < 208 && 192 ≤ x then
        let b : Block := #[.obsidian,.netherrack,.gravel,.lava][(x-192)/16]!
        c := blockTexel b .top (x%16*12/16) (y%16*12/16)
      else if 208 ≤ y && y < 224 && 224 ≤ x then
        let b : Block := if x < 240 then .soulSand else .glowstone
        c := blockTexel b .top (x%16*12/16) (y%16*12/16)
      else if 240 ≤ y && 192 ≤ x && x < 240 then
        let b : Block := if x < 208 then .ironBlock else if x < 224 then .goldBlock else .diamondBlock
        c := blockTexel b .top (x%16*12/16) (y%16*12/16)
      else if x < 64 && y ≥ 192 then
        let v := (y-192)%32
        let idx := (64*v+x)*4
        c := ⟨pigSkin.get! idx,pigSkin.get! (idx+1),pigSkin.get! (idx+2)⟩
        alpha := pigSkin.get! (idx+3)
      else if x == 255 && 96 ≤ y && y < 112 then
        let depth := y-96
        c := rgb (47+depth*2) (22+depth) (46+depth)
        alpha := (100+4*depth).toUInt8
      else if y == 112 && x == 224 then
        c := rgb 255 255 255
        alpha := 128
      else if y == 112 && x == 223 then
        c := rgb 255 255 255
        alpha := 204
      else if y == 112 && 192 ≤ x && x < 192+palette.size then
        c := palette[x-192]?.getD c
        if 215 ≤ x then alpha := 197
      else alpha := 0
      out := (((out.push c.r).push c.g).push c.b).push alpha
  return out

@[inline] private def vertex (buf : ByteArray) (p : Vec3) (u v light : Float) : ByteArray :=
  floatLE (floatLE (floatLE (floatLE (floatLE (floatLE buf p.x) p.y) p.z) u) v) light

def quad (buf : ByteArray) (a b c d : Vec3) (uv : RectUV) (light : Float := 1) : ByteArray := Id.run do
  let buf := vertex buf a uv.u₀ uv.v₀ light
  let buf := vertex buf b uv.u₁ uv.v₀ light
  let buf := vertex buf c uv.u₁ uv.v₁ light
  let buf := vertex buf a uv.u₀ uv.v₀ light
  let buf := vertex buf c uv.u₁ uv.v₁ light
  return vertex buf d uv.u₀ uv.v₁ light

inductive Side where | xp | xn | yp | yn | zp | zn
  deriving Inhabited, BEq

def corners (p : Vec3) (side : Side) (w h depth : Float := 1) : Vec3 × Vec3 × Vec3 × Vec3 :=
  let x := p.x; let y := p.y; let z := p.z
  match side with
  | .xp => (⟨x+w,y+h,z+depth⟩,⟨x+w,y+h,z⟩,⟨x+w,y,z⟩,⟨x+w,y,z+depth⟩)
  | .xn => (⟨x,y+h,z⟩,⟨x,y+h,z+depth⟩,⟨x,y,z+depth⟩,⟨x,y,z⟩)
  | .yp => (⟨x,y+h,z⟩,⟨x+w,y+h,z⟩,⟨x+w,y+h,z+depth⟩,⟨x,y+h,z+depth⟩)
  | .yn => (⟨x,y,z+depth⟩,⟨x+w,y,z+depth⟩,⟨x+w,y,z⟩,⟨x,y,z⟩)
  | .zp => (⟨x,y+h,z+depth⟩,⟨x+w,y+h,z+depth⟩,⟨x+w,y,z+depth⟩,⟨x,y,z+depth⟩)
  | .zn => (⟨x+w,y+h,z⟩,⟨x,y+h,z⟩,⟨x,y,z⟩,⟨x+w,y,z⟩)

structure SpriteFace where
  a : Vec3
  b : Vec3
  c : Vec3
  d : Vec3
  uv : RectUV
  shade : Float
  deriving Inhabited

abbrev SpriteModel := Array SpriteFace

def spriteModel (atlas : ByteArray) (i : Nat) : SpriteModel := Id.run do
  let (tx,ty) := ItemArt.position i
  let opaqueAt := fun (x y : Nat) =>
    x < 16 && y < 16 && (atlas[((ty+y)*256+tx+x)*4+3]?.getD 0) > 2

  let tex : RectUV := ⟨tx.toFloat/256,ty.toFloat/256,(tx+16).toFloat/256,(ty+16).toFloat/256⟩
  let mut out := #[]
  for face in [Side.zp,.zn] do
    let (a,b,c,d) := corners ⟨0,0,0⟩ face 16 16 1
    let uv := if face == .zn then {tex with u₀ := tex.u₁, u₁ := tex.u₀} else tex
    out := out.push ⟨a,b,c,d,uv,1⟩
  for y in [:16] do
    for x in [:16] do
      if !opaqueAt x y then continue
      let texel := region (tx+x) (ty+y) 1 1
      let base : Vec3 := ⟨x.toFloat,(15-y).toFloat,0⟩
      for (face,visible) in [(Side.xn,x == 0 || !opaqueAt (x-1) y),(.xp,!opaqueAt (x+1) y),
          (.yp,y == 0 || !opaqueAt x (y-1)),(.yn,!opaqueAt x (y+1))] do
        if visible then
          let (a,b,c,d) := corners base face 1 1 1
          out := out.push ⟨a,b,c,d,texel,if face == .yp then 1 else 0.72⟩
  return out

def spriteModels (atlas : ByteArray) : Std.HashMap Nat SpriteModel := Id.run do
  let mut models := ∅
  for row in [:16] do
    for col in [:16] do
      if let some i := ItemArt.atPixel (col*16) (row*16) then
        models := models.insert i (spriteModel atlas i)
  for j in [:ItemArt.bandItems.size] do
    if atlas.size ≥ (bandRow+128)*256*4 then models := models.insert (128+j) (spriteModel atlas (128+j))
  return models

def SpriteFace.draw (face : SpriteFace) (buf : ByteArray) (place : Vec3 → Vec3) (light : Float) :=
  quad buf (place face.a) (place face.b) (place face.c) (place face.d) face.uv (light*face.shade)

def drawSprite (buf : ByteArray) (model : SpriteModel) (place : Vec3 → Vec3) (light : Float := 1) :=
  model.foldl (fun buf face => face.draw buf place light) buf

theorem drawSprite_size (buf : ByteArray) (model : SpriteModel) (place : Vec3 → Vec3) (light : Float) :
    (drawSprite buf model place light).size = buf.size + model.size * 144 := by
  have scalar (out : ByteArray) (v : Float) : (floatLE out v).size = out.size + 4 := by
    simp only [floatLE, ByteArray.size_push, Nat.add_assoc]
  have vert (out : ByteArray) (p : Vec3) (u v s : Float) : (vertex out p u v s).size = out.size + 24 := by
    simp only [vertex, scalar, Nat.add_assoc]
  unfold drawSprite
  apply Array.foldl_induction (fun n (out : ByteArray) => out.size = buf.size + n*144)
  · simp
  · intro i out h
    simp only [SpriteFace.draw, quad, Id.run, pure, vert, h, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    all_goals omega

private def faceQuad (buf : ByteArray) (p : Vec3) (side : Side) (tex : RectUV)
    (w h d light : Float := 1) : ByteArray :=
  let (a,b,c,e) := corners p side w h d
  quad buf a b c e tex light

def furnaceGlow (w : World) (p anchor : Pos) (exposure : Float) : ByteArray :=
  let localCell := localPos p anchor
  let inView := localCell.x ≥ -28 && localCell.x ≤ 43 && localCell.z ≥ -28 && localCell.z ≤ 43 &&
    localCell.y ≥ -12 && localCell.y ≤ 19
  let front := w.get {p with z := p.z-1}
  if !inView || !(front.passable || front.isLeaves) then ByteArray.empty else
    let base := point localCell
    faceQuad ByteArray.empty {base with z := base.z-0.001} .zn (region 192 80 16 16) 1 1 1 exposure

private def sceneCells (world : World) (anchor : Pos) : Array Block := Id.run do
  let mut cells : Array Block := Array.emptyWithCapacity (74*34*74)
  for z in [0:74] do
    let columns := (Array.range 74).map fun (x : Nat) => world.column (anchor.x+x-29) (anchor.z+z-29)
    for y in [0:34] do
      for x in [0:74] do
        cells := cells.push (columns[x]! (anchor.y+y-13))
  return cells

def sceneMesh (world : World) (anchor : Pos) (farmland : Array (Pos × Fin 8) := #[]) : ByteArray := Id.run do
  let cells := sceneCells world anchor
  let mut out := ByteArray.emptyWithCapacity (3*1024*1024)
  for z in [1:73] do
    for y in [1:33] do
      for x in [1:73] do
        let i := (z*34+y)*74+x
        let b := cells[i]?.getD .air
        let p : Vec3 := ⟨x.toFloat-29,y.toFloat-13,z.toFloat-29⟩
        if b.crossedPlant then
          let uv := tile b .top
          let a := p.x+0.05; let c := p.x+0.95
          let d := p.z+0.05; let e := p.z+0.95
          out := quad out ⟨a,p.y+1,d⟩ ⟨c,p.y+1,e⟩ ⟨c,p.y,e⟩ ⟨a,p.y,d⟩ uv
          out := quad out ⟨c,p.y+1,d⟩ ⟨a,p.y+1,e⟩ ⟨a,p.y,e⟩ ⟨c,p.y,d⟩ uv
          continue
        if let .snowLayer m := b then
          let uv := tile b .top
          let h := (Block.snowHeight m).toFloat/1000
          out := faceQuad out p .yp uv 1 h 1
          for (neighbor,side) in [(i-2516,Side.zn),(i+2516,.zp),(i-1,.xn),(i+1,.xp)] do
            let adjacent := cells[neighbor]?.getD .air
            let low := match adjacent with
              | .snowLayer v => (Block.snowHeight v).toFloat/1000
              | b => if b.passable || b.seeThrough then 0 else 1
            if low < h then out := faceQuad out {p with y := p.y+low} side uv 1 (h-low) 1
          if (cells[i-74]?.getD .air).passable then out := faceQuad out p .yn uv 1 h 1 0.56
          continue
        if b.passable && !b.isLava && b != .fire then continue
        let visible := fun i =>
          let neighbor := cells[i]?.getD .air
          (neighbor.passable && !(neighbor.isLava && b.isLava)) ||
            ((neighbor.seeThrough || neighbor.isSpawner) && neighbor != b)
        if b == .fire then
          let tex := tile b .top
          let corner := fun (x y z : Float) => Vec3.mk (p.x+x) (p.y+y) (p.z+z)
          for (a,c) in [(0.15,0.85),(0.85,0.15)] do
            out := quad out (corner a 0 0.15) (corner c 0 0.85) (corner c 1 0.85) (corner a 1 0.15) tex
            out := quad out (corner c 0 0.85) (corner a 0 0.15) (corner a 1 0.15) (corner c 1 0.85) tex
          continue
        if b.isLava then
          let h := if (cells[i+74]?.getD .air).isLava then 1 else b.lavaNinths.toFloat/9
          let tex := tile .lava .top
          for (neighbor,side) in [(i-74,Side.yn),(i+74,.yp),(i-2516,.zn),(i+2516,.zp),(i-1,.xn),(i+1,.xp)] do
            if visible neighbor then out := faceQuad out p side tex 1 h 1
          continue
        if let .flora plant := b then
          if plant.id == 81 || plant.id == 86 then
            let cactus := plant.id == 81
            let inset : Float := if cactus then 1/16 else 0
            let origin := {p with x := p.x+inset,z := p.z+inset}
            for (neighbor,side,javaFace) in [(i-74,Side.yn,0),(i+74,.yp,1),(i-2516,.zn,2),(i+2516,.zp,3),(i-1,.xn,4),(i+1,.xp,5)] do
              let face := if javaFace ≤ 1 then Face.top else if !cactus && [3,4,2,5][plant.dataVal]! == javaFace then .right else .left
              if visible neighbor || (cactus && javaFace ≥ 2) then
                out := faceQuad out origin side (tile b face) (1-2*inset) 1 (1-2*inset)
            continue
        if b == .chest then
          let cell : Pos := ⟨anchor.x+(x:Int)-29,anchor.y+(y:Int)-13,anchor.z+(z:Int)-29⟩
          for (neighbor,side,id,light) in [(i-74,Side.yn,0,(0.5 : Float)),(i+74,.yp,1,1),
              (i-2516,.zn,2,0.8),(i+2516,.zp,3,0.8),(i-1,.xn,4,0.6),(i+1,.xp,5,0.6)] do
            if visible neighbor then out := faceQuad out p side (chestUV (Chests.faceTile world cell id)) 1 1 1 light
          continue
        let snowy := b == .grass && (cells[i+74]?.getD .air).isSnow
        let sideTile := fun f => if snowy then region 224 (bandRow+48+(if f == .left then 16 else 32)) 16 16 else tile b f
        if visible (i+1) then out := faceQuad out p .xp (sideTile .left)
        if visible (i-1) then out := faceQuad out p .xn (sideTile .left)
        if visible (i+74) then
          let wet := b == .farmland && farmland.any (fun (q,m) =>
            m.val > 0 && q == ⟨anchor.x+x-29,anchor.y+y-13,anchor.z+z-29⟩)
          out := faceQuad out p .yp (if wet then region 208 208 16 16 else tile b .top)
        if visible (i-74) then out := faceQuad out p .yn (bottomTile b) 1 1 1 0.56
        if visible (i+2516) then out := faceQuad out p .zp (sideTile (if b == .dispenser || b == .chest || b == .furnace then .left else .right))
        if visible (i-2516) then out := faceQuad out p .zn (sideTile .right)
  return out

private structure WaterFace where
  dist : Int
  a : Vec3
  b : Vec3
  c : Vec3
  d : Vec3
  flow : RectUV
  orientation : Float
  deriving Inhabited

private def waterBoundary (w : World) (anchor : Pos) : Array (Pos × Block) := Id.run do
  let mut result := #[]
  for cz in [:(anchor.z+43)/16-(anchor.z-28)/16+1 |>.toNat] do
    let kz := (anchor.z-28)/16+cz
    for cy in [:(anchor.y+19)/16-(anchor.y-12)/16+1 |>.toNat] do
      let ky := (anchor.y-12)/16+cy
      for cx in [:(anchor.x+43)/16-(anchor.x-28)/16+1 |>.toNat] do
        let kx := (anchor.x-28)/16+cx
        let some chunk := w.chunks[(kx,ky,kz)]? | continue
        for (i,b) in chunk do
          if !b.isWater then continue
          let p : Pos := ⟨kx*16+i%16,ky*16+i/16%16,kz*16+i/256⟩
          let d := localPos p anchor
          if d.x < -28 || d.x > 43 || d.z < -28 || d.z > 43 || d.y < -12 || d.y > 19 then continue
          result := result.push (p,b)
  return result

def waterMesh (w : World) (anchor viewer : Pos) : ByteArray := Id.run do
  let mut faces : Array WaterFace := #[]
  for (p,b) in waterBoundary w anchor do
    let d := localPos p anchor
    let neighbors : List (Side × Int × Int × Int) := [(.yp,0,1,0),(.yn,0,-1,0),(.xp,1,0,0),
      (.xn,-1,0,0),(.zp,0,0,1),(.zn,0,0,-1)]

    if (w.get {p with y := p.y+1}).isWater && neighbors.all (fun (_,ex,ey,ez) =>
        let n := w.get ⟨p.x+ex,p.y+ey,p.z+ez⟩
        n != .air && !n.isLeaves) then continue
    let base := point d
    let nw := WaterSurface.corner w p.x p.y p.z
    let ne := WaterSurface.corner w (p.x+1) p.y p.z
    let sw := WaterSurface.corner w p.x p.y (p.z+1)
    let se := WaterSurface.corner w (p.x+1) p.y (p.z+1)
    let surfaceVertex := fun (v : Vec3) =>
      if v.y == base.y then v else
        let height := if v.z == base.z then (if v.x == base.x then nw else ne)
                      else (if v.x == base.x then sw else se)
        {v with y := base.y+height.toInt64.toFloat/1000}
    let (dx,dz) := Physics.currentAt w p
    let vx := dx.toInt64.toFloat/24; let vz := dz.toInt64.toFloat/24
    let flow : RectUV := ⟨vx,vz,vx,vz⟩
    let falling := match b with | .flowing _ true => true | _ => false
    for (side,ex,ey,ez) in neighbors do
      let neighbor := w.get ⟨p.x+ex,p.y+ey,p.z+ez⟩
      if neighbor.isWater then continue
      if !neighbor.passable && !neighbor.isLeaves &&
          !(side == .yp && min (min nw ne) (min sw se) < 1000) then continue
      let px := 2*(p.x-viewer.x)+ex; let py := 2*(p.y-viewer.y)+ey; let pz := 2*(p.z-viewer.z)+ez
      let face : Float := match side with | .yp => 0 | .xp | .xn => 1 | .zp | .zn => 2 | .yn => 3
      let (a,b',c,d') := corners base side
      faces := faces.push ⟨px*px+py*py+pz*pz,surfaceVertex a,surfaceVertex b',
                          surfaceVertex c,surfaceVertex d',flow,face+(if falling then 4 else 0)⟩
  let mut out := ByteArray.emptyWithCapacity (faces.size*144)
  for f in faces.qsort (fun a b => a.dist > b.dist) do
    out := quad out f.a f.b f.c f.d f.flow f.orientation
  return out

abbrev Mat4 := Array Float

def mul4 (a b : Mat4) : Mat4 := Id.run do
  let mut result := Array.emptyWithCapacity 16
  for r in [0:4] do
    for c in [0:4] do
      let mut value := 0.0
      for k in [0:4] do value := value + a[4*r+k]! * b[4*k+c]!
      result := result.push value
  return result

def defaultFocal : Float := 1.38

def mvp (eye : Vec3) (yaw pitch aspect : Float) (roll : Float := 0) (focal : Float := defaultFocal)
    (hurtHeading : Float := 0) : Mat4 :=
  let k := 0.017453292519943295
  let a := yaw*k; let b := pitch*k
  let sy := a.sin; let cy := a.cos; let sp := b.sin; let cp := b.cos
  let f : Vec3 := ⟨-sy*cp,sp,cy*cp⟩
  let r : Vec3 := ⟨-cy,0,-sy⟩
  let u : Vec3 := ⟨sy*sp,cp,-cy*sp⟩
  let dot := fun (v : Vec3) => v.x*eye.x+v.y*eye.y+v.z*eye.z
  let view := #[r.x,r.y,r.z,-dot r,u.x,u.y,u.z,-dot u,f.x,f.y,f.z,-dot f,0,0,0,1]
  let view := if roll == 0 then view else
    let sr := (roll*k).sin; let cr := (roll*k).cos

    let x := (hurtHeading*k).sin; let z := (hurtHeading*k).cos
    let tilt := #[cr+x*x*(1-cr),z*sr,x*z*(1-cr),0, -z*sr,cr,x*sr,0,
                  x*z*(1-cr),-x*sr,cr+z*z*(1-cr),0, 0,0,0,1]
    mul4 tilt view
  let near := 0.045
  let far := 768.0
  mul4 #[focal/aspect,0,0,0, 0,focal,0,0, 0,0,far/(far-near),-near*far/(far-near), 0,0,1,0] view

def matrixBytes (m : Mat4) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity 64
  for c in [0:4] do
    for r in [0:4] do buf := floatLE buf m[r*4+c]!
  return buf

def project (m : Mat4) (p : Vec3) : Option (Float × Float) :=
  let row := fun (k : Nat) => m[k]! * p.x + m[k+1]! * p.y + m[k+2]! * p.z + m[k+3]!
  let depth := row 12
  if depth ≤ 0.045 then none else some (row 0/depth,row 4/depth)

def crackMesh (w : World) (p anchor : Pos) (elapsed duration : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 864
  let base := point (localPos p anchor)
  let tex := cracksUV (min 9 (10*elapsed/(max 1 duration)))
  let faces : List (Side × Pos) := [(.xp,⟨p.x+1,p.y,p.z⟩),(.xn,⟨p.x-1,p.y,p.z⟩),
    (.yp,⟨p.x,p.y+1,p.z⟩),(.yn,⟨p.x,p.y-1,p.z⟩),(.zp,⟨p.x,p.y,p.z+1⟩),(.zn,⟨p.x,p.y,p.z-1⟩)]
  for (side,neighbor) in faces do
    let b := w.get neighbor
    if b.passable || b.isLeaves then
      out := faceQuad out base side tex
  return out

def orientBody (origin : Vec3) (co si cr sr : Float) (p : Vec3) : Vec3 :=
  let x := cr*p.x-sr*p.y
  ⟨origin.x+co*x-si*p.z,origin.y+sr*p.x+cr*p.y,origin.z+si*x+co*p.z⟩

private def dropPart (buf : ByteArray) (origin offset size : Vec3) (angle : Float)
    (texture : Side → RectUV) (roll : Float := 0) (exposure : Float := 1) : ByteArray := Id.run do
  let transform := orientBody origin angle.cos angle.sin roll.cos roll.sin
  let mut out := buf
  for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
    let (a,b,c,d) := corners offset side size.x size.y size.z
    out := quad out (transform a) (transform b) (transform c) (transform d) (texture side) exposure
  return out

def dropCopies (count : Nat) : Nat :=
  if count == 0 then 0 else if count > 20 then 4 else if count > 5 then 3 else if count > 1 then 2 else 1

theorem dropCopies_bound (count : Nat) : dropCopies count ≤ min count 4 := by
  simp only [dropCopies, beq_iff_eq]
  repeat' split
  all_goals omega

private def dropOffsets : Array Vec3 := Id.run do
  let next := fun (s : Nat) => (s*25214903917+11)%281474976710656
  let coord := fun (s : Nat) => (s/16777216).toFloat/8388608-1
  let mut seed : Nat := 187 ^^^ 25214903917
  let mut offsets : Array Vec3 := #[⟨0,0,0⟩]
  for _ in [:3] do
    let x := next seed
    let y := next x
    let z := next y
    offsets := offsets.push ⟨coord x,coord y,coord z⟩
    seed := z
  return offsets

def dropMesh (origin : Vec3) (ageSteps : Nat) (b : Option Block) (sprite : Option SpriteModel)
    (count : Nat := 1) (hoverSeed : Nat := 0) (partialStep : Float := 0) (exposure : Float := 1) : ByteArray := Id.run do
  let age := (ageSteps.toFloat+partialStep)*0.4
  let phase := (hoverSeed%65536).toFloat*(2*3.141592653589793/65536)
  let angle := -(age/20+phase)
  let co := angle.cos
  let si := angle.sin
  let bob := 0.1 + 0.1*(age/10+phase).sin
  let tex := fun (material : Block) (s : Side) =>
    if s == .yn then bottomTile material
    else tile material (match s with
      | .yp | .yn => .top | .xp | .xn => .left | .zp => if material == .dispenser || material == .chest || material == .furnace then .left else .right | .zn => .right)
  let mut out := ByteArray.emptyWithCapacity (864*dropCopies count)
  for i in [:dropCopies count] do
    let d := dropOffsets[i]!
    let spread := if b.isSome then 0.2 else 0.15
    let pos : Vec3 := ⟨origin.x+spread*(co*d.x-si*d.z), origin.y+bob+spread*d.y,
      origin.z+spread*(si*d.x+co*d.z)⟩
    if let some mat := b then
      out := dropPart out pos ⟨-0.125,0,-0.125⟩ ⟨0.25,0.25,0.25⟩ angle (tex mat) 0 exposure
    else if let some model := sprite then
      let scale := 0.5/16
      let place := fun (p : Vec3) =>
        let x := (p.x-8)*scale
        let z := (p.z-0.5)*scale
        (⟨pos.x+co*x-si*z,pos.y+p.y*scale,pos.z+si*x+co*z⟩ : Vec3)
      out := drawSprite out model place exposure
    else
      out := dropPart out pos ⟨-0.08,0,-0.08⟩ ⟨0.16,0.16,0.16⟩ angle (tex .planks) 0 exposure
  return out

def creatureMesh (origin : Vec3) (yaw : Int) (time : Nat) (fleeing : Bool) (roll : Float := 0) (exposure : Float := 1) : ByteArray := Id.run do
  let heading := yaw.toInt64.toFloat*0.017453292519943295
  let orient := orientBody origin heading.cos heading.sin roll.cos roll.sin
  let gait := ((time%1200).toFloat*(if fleeing then 0.25 else 0.16)).sin * 0.36
  let mut mesh := ByteArray.emptyWithCapacity 5184
  let parts : List (Nat × Vec3 × Vec3 × Float) := [
    (4,⟨-0.215,0.60,0.0⟩,⟨0.20,0.60,0.25⟩,gait),
    (4,⟨0.015,0.60,0.0⟩,⟨0.20,0.60,0.25⟩,-gait),
    (2,⟨-0.235,1.32,0.0⟩,⟨0.47,0.74,0.28⟩,0),
    (3,⟨-0.365,1.31,0.0⟩,⟨0.14,0.64,0.19⟩,-gait-0.24),
    (3,⟨0.225,1.31,0.0⟩,⟨0.14,0.64,0.19⟩,gait-0.24),
    (0,⟨-0.22,1.75,0.0⟩,⟨0.44,0.44,0.44⟩,0)]
  for (part,pivot,extent,tilt) in parts do
    let ct := tilt.cos; let st := tilt.sin
    let transform := fun (p : Vec3) =>
      let x := p.x+pivot.x
      let y := p.y*ct - p.z*st + pivot.y
      let z := p.y*st + p.z*ct + pivot.z
      orient ⟨x,y,z⟩
    for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
      let texture := if part == 0 && side != .zp then 1 else part
      let tex := region (64+texture*16) 64 16 16
      let (a,b,c,d) := corners ⟨0,-extent.y,-extent.z/2⟩ side extent.x extent.y extent.z
      let light := if side == .zp && part == 0 then 1.45 else if side == .yn then 0.83 else 1.16
      mesh := quad mesh (transform a) (transform b) (transform c) (transform d) tex (exposure*light)
  return mesh

def turnHead (head : Float × Float) (p : Vec3) : Vec3 :=
  let (r,t) := head
  let y := p.y*t.cos - p.z*t.sin
  let z := p.y*t.sin + p.z*t.cos
  ⟨p.x*r.cos - z*r.sin, y, p.x*r.sin + z*r.cos⟩

def pigMesh (origin : Vec3) (yaw : Int) (stride : Nat) (roll : Float := 0) (exposure : Float := 1)
    (head : Float × Float := (0,0)) : ByteArray := Id.run do
  let heading := yaw.toInt64.toFloat*0.017453292519943295
  let gait := (stride.toFloat*0.130899694).sin*0.055
  let row := 192
  let parts : List (Vec3 × Vec3 × Nat × Nat × Nat × Nat × Nat) := [
    (⟨-0.31,0.31,-0.48⟩,⟨0.62,0.50,0.91⟩,28,8,10,8,8),
    (⟨-0.25,0.42,0.22⟩,⟨0.50,0.50,0.45⟩,0,0,8,8,8),
    (⟨-0.25,0,-0.37+gait⟩,⟨0.18,0.35,0.20⟩,0,16,4,6,4),
    (⟨0.07,0,-0.37-gait⟩,⟨0.18,0.35,0.20⟩,0,16,4,6,4),
    (⟨-0.25,0,0.15-gait⟩,⟨0.18,0.35,0.20⟩,0,16,4,6,4),
    (⟨0.07,0,0.15+gait⟩,⟨0.18,0.35,0.20⟩,0,16,4,6,4)]
  let mut mesh := ByteArray.empty
  for (offset,size,u,v,w,h,d) in parts do
    let tex := fun (side : Side) => match side with
      | .zp => region (u+d) (row+v+d) w h | .zn => region (u+2*d+w) (row+v+d) w h
      | .xp => region u (row+v+d) d h | .xn => region (u+d+w) (row+v+d) d h
      | .yp => region (u+d) (row+v) w d | .yn => region (u+d+w) (row+v) w d
    if u == 0 && v == 0 then

      let neck : Vec3 := ⟨0,offset.y+size.y/2,offset.z⟩
      let world := orientBody origin heading.cos heading.sin roll.cos roll.sin
      let place := fun (q : Vec3) =>
        let r := turnHead head ⟨q.x-neck.x,q.y-neck.y,q.z-neck.z⟩
        world ⟨r.x+neck.x,r.y+neck.y,r.z+neck.z⟩
      for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
        let (a,b,c,e) := corners offset side size.x size.y size.z
        mesh := quad mesh (place a) (place b) (place c) (place e) (tex side) exposure
    else
      mesh := dropPart mesh origin offset size heading tex roll exposure
  return mesh

def blockBand : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (256*128*4)
  for y in [:128] do
    for x in [:256] do
      let face := if y%48 < 16 then Face.top else if y%48 < 32 then .left else .right
      let mut c := rgb 255 255 255
      let mut alpha : UInt8 := 0
      if y ≥ 120 && x ≥ 192 then
        let k := (x-192)/8; let u := x%8; let v := y-120
        let dx := (2*u:Int)-7; let dy := (2*v:Int)-7
        alpha := if dx*dx+dy*dy ≤ 6*(k+1) && (u*5+v*3+k)%4 != 0 then 255 else 0
      else if y ≥ 96 then
        if let some i := ItemArt.atPixel x (bandRow+y) then
          let sample := ItemArt.pixel i (x%16) (y%16)
          c := sample.1; alpha := sample.2
      else if 224 ≤ x && x < 240 && 64 ≤ y && y < 96 then
        let light := if y < 80 then 85 else 73
        c := if y%16 < 4 then shade (rgb 240 245 248) light else blockTexel .dirt face (x%16*12/16) (y%16*12/16)
        alpha := 255
      else if 80 ≤ y && 240 ≤ x then
        c := blockTexel .sandstone .top (x%16*12/16) (y%16*12/16)
        alpha := 255
      else if let some b := bandBlocks[16*(y/48)+x/16]? then
        let u := x%16; let v := y%16
        if let .flora plant := b then
          if plant.crossed then
            let texel := plantTexel plant u v
            c := texel.1
            alpha := texel.2
          else
            c := blockTexel b face (u*12/16) (v*12/16)
            alpha := 255
        else if b == .fire then
          let height := 4+(3*u+u/3)%10
          c := rgb 255 (65+(16-v)*9) 12
          alpha := if v+height ≥ 16 then 235 else 0
        else
          c := blockTexel b face (u*12/16) (v*12/16)
          alpha := if b.isLeaves then leafCoverage u v else if b == .ice then 185 else if b == .glass && 0 < u && u < 15 && 0 < v && v < 15 && u != v+3 && u != v+4 then 0 else 255
      out := (((out.push c.r).push c.g).push c.b).push alpha
  return out

def cowAtlas (skin : ByteArray) (spider sheep fur : ByteArray) : ByteArray := Id.run do
  let mut sheet := ByteArray.emptyWithCapacity (256*32*4)
  for y in [:32] do
    for x in [:256] do
      let source := if x < 64 then skin else if x < 128 then sheep else if x < 192 then spider else fur
      let i := 4*(y*64+x%64)
      sheet := (((sheet.push source[i]!).push source[i+1]!).push source[i+2]!).push source[i+3]!
  return sheet

private def creatureBoxes (world : Vec3 → Vec3) (parts : List (Vec3 × Vec3 × Nat × Nat × Nat × Nat × Nat × Float × Float))
    (exposure : Float) (head : Float × Float := (0,0)) (isHead : Vec3 → Bool := fun _ => false) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (parts.length*36*24)
  for (joint,offset,w,h,d,u,v,angle,grow) in parts do
    let co := angle.cos
    let si := angle.sin
    let turned := isHead joint
    let place := fun (p : Vec3) =>
      let p := if turned then turnHead head p else p
      world ⟨(joint.x+p.x)/16,(24-joint.y+co*p.y-si*p.z)/16,(-joint.z+si*p.y+co*p.z)/16⟩
    let v := v+320
    for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
      let uv := match side with
        | .zp => region (u+d) (v+d) w h | .zn => region (u+2*d+w) (v+d) w h
        | .xp => region u (v+d) d h | .xn => region (u+d+w) (v+d) d h
        | .yp => region (u+d) v w d | .yn => region (u+d+w) v w d
      let base : Vec3 := ⟨offset.x-grow,-offset.y-h.toFloat-grow,-offset.z-d.toFloat-grow⟩
      let (a,b,c,e) := corners base side (w.toFloat+2*grow) (h.toFloat+2*grow) (d.toFloat+2*grow)
      out := quad out (place a) (place b) (place c) (place e) uv exposure
  return out

def sheepMesh (origin : Vec3) (yaw : Int) (stride : Nat) (woolly : Bool) (roll : Float := 0) (exposure : Float := 1)
    (head : Float × Float := (0,0)) : ByteArray :=
  let heading := yaw.toInt64.toFloat*0.017453292519943295
  let world := orientBody origin heading.cos heading.sin roll.cos roll.sin
  let gait := (stride.toFloat*0.130899694).sin*0.75
  let halfTurn := 1.5707963267948966
  let legs := fun (u grow : Float) (h : Nat) => [(⟨-3,12,7⟩,(⟨-2,0,-2⟩ : Vec3),4,h,4,(u.toUInt32.toNat),16,gait,grow),
    (⟨3,12,7⟩,⟨-2,0,-2⟩,4,h,4,u.toUInt32.toNat,16,-gait,grow),(⟨-3,12,-5⟩,⟨-2,0,-2⟩,4,h,4,u.toUInt32.toNat,16,-gait,grow),
    (⟨3,12,-5⟩,⟨-2,0,-2⟩,4,h,4,u.toUInt32.toNat,16,gait,grow)]
  let shorn : List (Vec3 × Vec3 × Nat × Nat × Nat × Nat × Nat × Float × Float) :=
    [(⟨0,6,-8⟩,⟨-3,-4,-6⟩,6,6,8,64,0,0,0),(⟨0,5,2⟩,⟨-4,-10,-7⟩,8,16,6,92,8,halfTurn,0)] ++ legs 64 0 12
  let fleece : List (Vec3 × Vec3 × Nat × Nat × Nat × Nat × Nat × Float × Float) :=
    [(⟨0,6,-8⟩,⟨-3,-4,-4⟩,6,6,6,192,0,0,0.6),(⟨0,5,2⟩,⟨-4,-10,-7⟩,8,16,6,220,8,halfTurn,1.75)] ++ legs 192 0.5 6
  creatureBoxes world (if woolly then shorn ++ fleece else shorn) exposure head
    (fun j => j.x == 0 && j.y == 6 && j.z == -8)

def cowMesh (origin : Vec3) (yaw : Int) (stride : Nat) (roll : Float := 0) (exposure : Float := 1)
    (head : Float × Float := (0,0)) : ByteArray := Id.run do
  let heading := yaw.toInt64.toFloat*0.017453292519943295
  let world := orientBody origin heading.cos heading.sin roll.cos roll.sin
  let gait := (stride.toFloat*0.130899694).sin*0.75
  let halfTurn := 1.5707963267948966
  let parts : List (Vec3 × Vec3 × Nat × Nat × Nat × Nat × Nat × Float) := [
    (⟨0,4,-8⟩,⟨-4,-4,-6⟩,8,8,6,0,0,0),
    (⟨0,3,-7⟩,⟨-4,-5,-4⟩,1,3,1,22,0,0),
    (⟨0,3,-7⟩,⟨3,-5,-4⟩,1,3,1,22,0,0),
    (⟨0,14,6⟩,⟨-2,-3,0⟩,4,6,2,52,0,halfTurn),
    (⟨0,5,2⟩,⟨-6,-10,-7⟩,12,18,10,18,4,halfTurn),
    (⟨-4,12,7⟩,⟨-2,0,-2⟩,4,12,4,0,16,gait),
    (⟨4,12,7⟩,⟨-2,0,-2⟩,4,12,4,0,16,-gait),
    (⟨-4,12,-6⟩,⟨-2,0,-2⟩,4,12,4,0,16,-gait),
    (⟨4,12,-6⟩,⟨-2,0,-2⟩,4,12,4,0,16,gait)]
  let mut out := ByteArray.emptyWithCapacity (9*36*24)
  for (joint,offset,w,h,d,u,v,angle) in parts do
    let co := angle.cos
    let si := angle.sin

    let turned := joint.z == -8 && joint.y == 4 || joint.z == -7 && joint.y == 3
    let place := fun (p : Vec3) =>
      let p := if turned then turnHead head p else p
      world ⟨(joint.x+p.x)/16,(24-joint.y+co*p.y-si*p.z)/16,(-joint.z+si*p.y+co*p.z)/16⟩
    let v := v+320
    for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
      let uv := match side with
        | .zp => region (u+d) (v+d) w h | .zn => region (u+2*d+w) (v+d) w h
        | .xp => region u (v+d) d h | .xn => region (u+d+w) (v+d) d h
        | .yp => region (u+d) v w d | .yn => region (u+d+w) v w d
      let base : Vec3 := ⟨offset.x,-offset.y-h.toFloat,-offset.z-d.toFloat⟩
      let (a,b,c,e) := corners base side w.toFloat h.toFloat d.toFloat
      out := quad out (place a) (place b) (place c) (place e) uv exposure
  return out

private def solidPart (out : ByteArray) (place : Vec3 → Vec3) (lo size : Vec3) (paint : RectUV) (exposure : Float) : ByteArray := Id.run do
  let mut buf := out
  for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
    let (a,b,c,d) := corners lo side size.x size.y size.z
    let shade := match side with | .yp => 1 | .xn | .xp => 0.78 | .yn => 0.58 | _ => 0.9
    buf := quad buf (place a) (place b) (place c) (place d) paint (exposure*shade)
  return buf

def skeletonMesh (origin : Vec3) (yaw : Int) (time : Nat) (roll : Float := 0) (exposure : Float := 1) : ByteArray := Id.run do
  let heading := yaw.toInt64.toFloat*0.017453292519943295
  let place := orientBody origin heading.cos heading.sin roll.cos roll.sin
  let mut out := ByteArray.empty
  let gait := ((time%360).toFloat*0.13).sin*0.08
  let bone := swatch 17
  for (p,d) in ([(⟨-0.22,1.42,-0.20⟩,⟨0.44,0.40,0.42⟩),
      (⟨-0.16,1.36,-0.13⟩,⟨0.32,0.09,0.32⟩),(⟨-0.06,0.75,-0.09⟩,⟨0.12,0.63,0.12⟩),
      (⟨-0.18,0.65,-0.10⟩,⟨0.36,0.12,0.20⟩),(⟨-0.24,1.28,-0.09⟩,⟨0.48,0.09,0.18⟩),
      (⟨-0.18,0.02,gait-0.06⟩,⟨0.11,0.65,0.12⟩),(⟨0.07,0.02,-gait-0.06⟩,⟨0.11,0.65,0.12⟩),
      (⟨-0.30,1.16,-0.03⟩,⟨0.10,0.11,0.40⟩),(⟨0.20,1.20,-0.04⟩,⟨0.10,0.11,0.33⟩)] : List (Vec3 × Vec3)) do
    out := solidPart out place p d bone exposure
  for n in [:3] do
    out := solidPart out place ⟨-0.18,0.89+n.toFloat*0.13,-0.08⟩ ⟨0.36,0.065,0.21⟩ bone exposure
  for x in [-0.15,0.035] do
    out := solidPart out place ⟨x,1.58,0.22⟩ ⟨0.115,0.09,0.006⟩ (swatch 20) exposure
  out := solidPart out place ⟨-0.035,1.48,0.22⟩ ⟨0.07,0.06,0.006⟩ (swatch 19) exposure
  let some uv := itemSpriteUV "overworld:bow" | return out
  return quad out (place ⟨-0.50,1.55,0.36⟩) (place ⟨0.05,1.55,0.36⟩)
    (place ⟨0.05,0.87,0.36⟩) (place ⟨-0.50,0.87,0.36⟩) uv exposure

def cameraOffset (axes : Mat4) (p : Vec3) (x y z : Float) : Vec3 :=
  ⟨p.x+axes[0]!*x+axes[4]!*y+axes[12]!*z,
   p.y+axes[1]!*x+axes[5]!*y+axes[13]!*z,
   p.z+axes[2]!*x+axes[6]!*y+axes[14]!*z⟩

def fishingMesh (bobber tip eye : Vec3) (axes : Mat4) (height focal exposure : Float) : ByteArray := Id.run do
  let corner := fun x y => cameraOffset axes bobber x y 0
  let mut out := quad {} (corner (-0.25) 0.25) (corner 0.25 0.25)
    (corner 0.25 (-0.25)) (corner (-0.25) (-0.25)) (region 176 128 16 16) exposure
  let start := {bobber with y := bobber.y+0.25}
  let camera := fun (p : Vec3) (r : Nat) =>
    axes[r]!*(p.x-eye.x)+axes[r+1]!*(p.y-eye.y)+axes[r+2]!*(p.z-eye.z)
  let mut a := start
  for i in [:16] do
    let t := (i+1).toFloat/16
    let linear := start.lerp tip t
    let b := {linear with y := start.y+(tip.y-start.y)*(t*t+t)/2}
    let za := max 0.045 (camera a 12)
    let zb := max 0.045 (camera b 12)
    let dx := camera b 0/zb-camera a 0/za
    let dy := camera b 4/zb-camera a 4/za
    let den := max 0.00000001 ((dx*dx+dy*dy).sqrt*height*focal)
    let edge := fun (p : Vec3) (z : Float) => cameraOffset axes p (-dy*z/den) (dx*z/den) 0
    out := quad out (edge a za) (edge b zb) (edge b (-zb)) (edge a (-za)) (swatch 0) 0
    a := b
  return out

def fishingSplash (center : Vec3) (axes : Mat4) (seed ageMs : Nat) (exposure : Float) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (12*6*24)
  let t := ageMs.toFloat/1000
  for i in [:12] do
    let unit := fun (channel : Nat) => ((hash (seed,i,channel)).toNat%1024).toFloat/1024
    let bubble := i < 6
    if t > (if bubble then 0.25 else 0.40)+0.15*unit 4 then continue
    let dx := (unit 0-0.5)*0.5
    let dz := (unit 1-0.5)*0.5
    let lift := if bubble then -0.07+t*0.45 else t*(1.35+unit 2)-4.4*t*t
    let p : Vec3 := ⟨center.x+dx*(1+2*t),center.y+lift,center.z+dz*(1+2*t)⟩
    let r := if bubble then 0.035+0.025*unit 3 else 0.09+0.06*unit 3
    let corners := fun x y => cameraOffset axes p x y 0
    let frame := (seed+i)%4
    let uv := if bubble then region 208 128 8 8 else region (192+8*(frame%2)) (128+8*(frame/2)) 8 8
    out := quad out (corners (-r) r) (corners r r) (corners r (-r)) (corners (-r) (-r)) uv exposure
  return out

def arrowMesh (a : Arrows.Arrow) (anchor : Pos) : ByteArray := Id.run do
  let vx := a.velocity.x.toInt64.toFloat; let vy := a.velocity.y.toInt64.toFloat; let vz := a.velocity.z.toInt64.toFloat
  let yaw := Float.atan2 vx vz
  let pitch := Float.atan2 vy (vx*vx+vz*vz).sqrt
  let (cy,sy) := (yaw.cos,yaw.sin); let (cp,sp) := (pitch.cos,pitch.sin)
  let feet := fun (n c : Int) => (n-1000*c).toInt64.toFloat/1000
  let pos : Vec3 := ⟨feet a.pos.x anchor.x,feet a.pos.y anchor.y,feet a.pos.z anchor.z⟩
  let place := fun (p : Vec3) =>
    let z := cp*p.z-sp*p.y
    (⟨pos.x+cy*p.x+sy*z,pos.y+sp*p.z+cp*p.y,pos.z-sy*p.x+cy*z⟩ : Vec3)
  let out := solidPart {} place ⟨-0.018,-0.018,-0.68⟩ ⟨0.036,0.036,0.64⟩ (tile .wood .right) 1
  let out := solidPart out place ⟨-0.044,-0.044,-0.10⟩ ⟨0.088,0.088,0.10⟩ (swatch 18) 1
  let out := solidPart out place ⟨-0.07,-0.008,-0.67⟩ ⟨0.14,0.016,0.15⟩ (swatch 6) 1
  return solidPart out place ⟨-0.008,-0.07,-0.67⟩ ⟨0.016,0.14,0.15⟩ (swatch 6) 1

def spiderMesh (origin : Vec3) (yaw : Int) (stride : Nat) (roll : Float := 0) (exposure : Float := 1) : ByteArray := Id.run do
  let heading := yaw.toInt64.toFloat*0.017453292519943295
  let world := orientBody origin heading.cos heading.sin roll.cos roll.sin
  let box := fun (mesh : ByteArray) (joint offset : Vec3) (w h d u v : Nat) (swing tilt : Float) => Id.run do
    let mut buf := mesh
    let place := fun (p : Vec3) =>
      let x := swing.cos*p.x+swing.sin*p.z
      let z := -swing.sin*p.x+swing.cos*p.z
      world ⟨(joint.x+tilt.cos*x-tilt.sin*p.y)/16,(9+joint.y+tilt.sin*x+tilt.cos*p.y)/16,(joint.z+z)/16⟩
    for side in [Side.xp,.xn,.yp,.yn,.zp,.zn] do
      let u := 128+u
      let v := 320+v
      let uv := match side with
        | .zp => region (u+d) (v+d) w h | .zn => region (u+2*d+w) (v+d) w h
        | .xp => region u (v+d) d h | .xn => region (u+d+w) (v+d) d h
        | .yp => region (u+d) v w d | .yn => region (u+d+w) v w d
      let (a,b,c,e) := corners offset side w.toFloat h.toFloat d.toFloat
      buf := quad buf (place a) (place b) (place c) (place e) uv exposure
    return buf
  let mut out := box ByteArray.empty ⟨0,0,3⟩ ⟨-4,-4,0⟩ 8 8 8 32 4 0 0
  out := box out ⟨0,0,0⟩ ⟨-3,-3,-3⟩ 6 6 6 0 0 0 0
  out := box out ⟨0,0,-9⟩ ⟨-5,-4,-6⟩ 10 8 12 0 12 0 0
  let phases := #[0.0,3.141593,1.570796,4.712389]
  let resting := #[0.785398,0.392699,-0.392699,-0.785398]
  for j in [:4] do
    let t := stride.toFloat*0.1309+phases[j]!
    for left in [false,true] do
      let side : Float := if left then -1 else 1
      let tilt := (if j == 0 || j == 3 then 0.785398 else 0.581195)
      let swing := side*(resting[j]!+0.24*(2*t).cos)
      out := box out ⟨4*side,0,j.toFloat-2⟩ ⟨if left then -15 else -1,-1,-1⟩ 16 2 2 18 0 swing (-side*(tilt+0.13*t.sin))
  return out

def deathMesh (p : DeathPose.Pose) (anchor : Pos) (partialTick exposure : Float) : ByteArray := Id.run do
  let feet : Vec3 := ⟨(p.x-1000*anchor.x).toInt64.toFloat/1000,
    (p.y-1000*anchor.y).toInt64.toFloat/1000,(p.z-1000*anchor.z).toInt64.toFloat/1000⟩
  let age := p.age.toFloat+partialTick
  if p.age < DeathPose.bodyTicks then
    let roll := DeathPose.angle age
    return match p.kind with
      | .skeleton => skeletonMesh feet p.yaw 0 roll exposure
      | .walker => creatureMesh feet p.yaw 0 false roll exposure
      | .spider => spiderMesh feet p.yaw 0 (2*roll) exposure
      | .cow => cowMesh feet p.yaw 0 roll exposure
      | .pig => pigMesh feet p.yaw 0 roll exposure
      | .sheep => sheepMesh feet p.yaw 0 true roll exposure
  let t := (age-DeathPose.bodyTicks.toFloat)/13
  let mut out := ByteArray.empty
  for i in [:20] do
    let phase := i.toFloat*2.399963229728653
    let radius := (0.18+0.48*t)*(0.5+(i%5).toFloat/8)
    let center : Vec3 := ⟨feet.x+radius*phase.cos,feet.y+0.18+(i%7).toFloat/14+0.55*t,feet.z+radius*phase.sin⟩
    let size := 0.09*(1-t)
    out := dropPart out center ⟨-size/2,0,-size/2⟩ ⟨size,size,size⟩ phase (fun _ => swatch (if i%3 == 0 then 6 else 17)) 0 exposure
  return out

private def starDirections : Array Vec3 := Id.run do
  let mut result := #[]
  for i in [0:225] do
    let y := (i.toFloat+1)/226
    let angle := i.toFloat*2.399963229728653
    let r := (1-y*y).sqrt
    result := result.push ⟨r*angle.cos,y,r*angle.sin⟩
  return result

private def skySquare (buf : ByteArray) (camera : Mat4) (p : Vec3) (aspect size : Float)
    (tex : RectUV) (light : Float := 1) : ByteArray := Id.run do
  let some (x,y) := project camera p | return buf
  let h := size; let w := h/aspect
  if x.abs > 1+w || y.abs > 1+h || p.y < -0.08 then return buf
  return quad buf ⟨x-w,y+h,0⟩ ⟨x+w,y+h,0⟩ ⟨x+w,y-h,0⟩ ⟨x-w,y-h,0⟩ tex light

def skyMesh (skyCamera : Mat4) (aspect : Float) (l : Daylight.Light) (wet : Bool := false) : ByteArray := Id.run do
  let mut out := quad (ByteArray.emptyWithCapacity 12000) ⟨-1,1,0⟩ ⟨1,1,0⟩ ⟨1,-1,0⟩ ⟨-1,-1,0⟩ ⟨0,0,1,1⟩
  if wet then return out
  if l.starStrength > 0.02 then
    for i in [0:starDirections.size] do
      out := skySquare out skyCamera starDirections[i]! aspect (0.0015+0.00075*(i%3).toFloat)
        (swatch 0) (0.30+0.65*l.starStrength)
  let sun : Vec3 := ⟨l.sunX,l.sunY,0⟩
  let moon : Vec3 := ⟨-l.sunX,-l.sunY,0⟩
  out := skySquare out skyCamera sun aspect 0.065 (swatch 10)
  out := skySquare out skyCamera sun aspect 0.047 (swatch 11)
  return skySquare out skyCamera moon aspect 0.043 (swatch 12)

def lightBytes (l : Daylight.Light) (pitch : Float) (wet : Bool := false) (time : Nat := 0) (eyeY : Float := 0)
    (nether inLava : Bool := false) : ByteArray := Id.run do
  let a := l.ambient
  let ambient : Daylight.Tint := if wet then ⟨0.48,0.79,0.97⟩ else ⟨1,1,1⟩
  let horizon := if inLava then (⟨0.60,0.10,0.00⟩ : Daylight.Tint) else if wet then (⟨0.04*a.r,0.23*a.g,0.39*a.b⟩ : Daylight.Tint) else l.horizon
  let zenith := if inLava then horizon else if wet then (⟨0.18*a.r,0.47*a.g,0.66*a.b⟩ : Daylight.Tint) else l.zenith
  let mut out := ByteArray.emptyWithCapacity 64
  for c in [ambient.r,ambient.g,ambient.b,0,horizon.r,horizon.g,horizon.b,(if nether then 15 else (Daylight.skySubtraction time).toFloat),
            zenith.r,zenith.g,zenith.b,(pitch*0.017453292519943295).sin,
            (time%3200).toFloat/50,eyeY,if inLava then 0 else if wet then 0.5 else if nether then 4 else 20,
            if inLava then 1.3 else if wet then 10 else if nether then 26 else 20] do
    out := floatLE out c
  return out

def cropMesh (mesh : ByteArray) (soil anchor : Pos) (age : Fin 8) : ByteArray := Id.run do
  let x := (soil.x-anchor.x).toInt64.toFloat
  let y := (soil.y+1-anchor.y).toInt64.toFloat
  let z := (soil.z-anchor.z).toInt64.toFloat
  let uv := region (16*age.val) 176 16 16
  let mut out := mesh
  for offset in [(0.27 : Float),0.73] do
    out := quad out ⟨x,y+1,z+offset⟩ ⟨x+1,y+1,z+offset⟩ ⟨x+1,y,z+offset⟩ ⟨x,y,z+offset⟩ uv
    out := quad out ⟨x+offset,y+1,z+1⟩ ⟨x+offset,y+1,z⟩ ⟨x+offset,y,z⟩ ⟨x+offset,y,z+1⟩ uv
  return out

end Voxel.Geometry
