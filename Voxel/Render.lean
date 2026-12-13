import Voxel.World
import Voxel.Matrix

namespace Voxel

def frameWidth : Nat := 384
def frameHeight : Nat := 240

structure RGB where
  r : UInt8
  g : UInt8
  b : UInt8

def rgb (r g b : Nat) : RGB := ⟨r.toUInt8, g.toUInt8, b.toUInt8⟩

def shade (c : RGB) (percent : Nat) : RGB :=
  rgb (c.r.toNat * percent / 100) (c.g.toNat * percent / 100) (c.b.toNat * percent / 100)

@[inline] private def pixel (buf : ByteArray) (x y : Int) (c : RGB) : ByteArray := Id.run do
  if x < 0 || y < 0 || x ≥ frameWidth || y ≥ frameHeight then return buf
  let i := (y.toNat * frameWidth + x.toNat) * 4
  return ((buf.set! i c.r).set! (i+1) c.g).set! (i+2) c.b

private def rect (buf : ByteArray) (x y : Int) (w h : Nat) (c : RGB) : ByteArray := Id.run do
  let mut out := buf
  for dy in [0:h] do
    for dx in [0:w] do
      out := pixel out (x + dx) (y + dy) c
  return out

private def wave (x period : Nat) : Nat :=
  let t := x % (period*2)
  min t (period*2-t)

private def background : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (frameWidth * frameHeight * 4)
  for y in [0:frameHeight] do
    for x in [0:frameWidth] do
      let ridge := 104 + wave (x+47) 31 / 3 + wave x 83 / 4
      let nearRidge := 132 + wave (x+23) 65 / 4 + wave (x+3) 17 / 4
      let t := min y 132
      let c := if y ≥ nearRidge then rgb 133 166 151
        else if y ≥ ridge then rgb 160 188 180
        else rgb (100 + t*98/132) (166 + t*58/132) (208 + t*23/132)
      out := (((out.push c.r).push c.g).push c.b).push 255

  out := rect out 311 21 15 15 (rgb 255 242 192)
  out := rect out 313 23 11 11 (rgb 255 249 215)
  for (cx, cy) in [(20,39), (75,64), (185,28), (256,53), (346,66)] do
    out := rect out cx (cy+3) 28 4 (rgb 211 230 230)
    out := rect out (cx+3) cy 19 5 (rgb 239 246 236)
    out := rect out (cx+11) (cy-3) 12 6 (rgb 246 250 239)
  return out

private inductive ScreenAxis where | across | down

private def camera : Matrix ScreenAxis Axis
  | .across, .x => 12
  | .across, .y => 0
  | .across, .z => -12
  | .down, .x => 6
  | .down, .y => -12
  | .down, .z => 6

private def project (dx dy dz : Int) : Int × Int :=
  let v : Matrix Axis Unit := fun axis _ => match axis with
    | .x => dx | .y => dy | .z => dz
  let projected := Matrix.mul3 camera v
  (192 + projected .across (), 109 + projected .down ())

inductive Face where | top | left | right
  deriving BEq

private def pigment (block : Block) (face : Face) (u v : Nat) : RGB := Id.run do
  let grain := (u*17 + v*31 + (u+3)*(v+1)*11 + u*u*3) % 23
  let tint := if grain < 4 then 84 else if grain > 19 then 108 else 100
  let c := match block with
    | .fire => rgb 255 (90+grain*4) 12
    | .air => rgb 255 255 255
    | .grass =>
      if face == .top then
        if grain == 3 || (v % 5 == 3 && u % 7 == 3) then rgb 130 175 81 else rgb 106 158 70
      else if v < 2 + (u*7+3) % 3 then rgb 88 140 65 else rgb 142 99 67
    | .dirt => if grain == 5 then rgb 174 139 96 else rgb 145 103 70
    | .cobble => if (u+(v/4)*3)%6 == 0 || v%4 == 0 then rgb 71 73 69 else rgb (103+grain) (105+grain) (101+grain)
    | .stone => if (u+2*v) % 15 < 2 then rgb 124 132 129 else rgb 148 153 146
    | .wood =>
      if face == .top then
        let ring := min (min u (11-u)) (min v (11-v))
        if ring % 3 == 0 then rgb 125 92 55 else rgb 182 148 90
      else if (u*3 + v/7) % 8 < 3 then rgb 93 70 46 else rgb 127 98 59
    | .spruceWood =>
      if face == .top then
        let ring := min (min u (11-u)) (min v (11-v))
        if ring % 3 == 0 then rgb 94 70 42 else rgb 160 128 78
      else if (u*3 + v/7) % 8 < 3 then rgb 46 29 12 else rgb 60 40 18
    | .birchWood =>
      if face == .top then
        let ring := min (min u (11-u)) (min v (11-v))
        if ring % 3 == 0 then rgb 158 136 88 else rgb 196 179 123
      else if (u*5 + v*3) % 13 < 2 then rgb 52 50 44 else rgb 216 215 210
    | .spruceLeaves => if grain < 6 then rgb 50 82 50 else if grain > 17 then rgb 82 120 82 else rgb 64 100 64
    | .birchLeaves => if grain < 6 then rgb 88 118 60 else if grain > 17 then rgb 132 168 88 else rgb 108 145 72
    | .leaves => if grain < 6 then rgb 70 119 59 else if grain > 17 then rgb 112 158 68 else rgb 85 139 65
    | .workbench =>
      if (face == .top && (u%4 == 0 || v%4 == 0)) || u < 2 || u > 9 then rgb 91 62 33 else rgb (150+grain) (100+grain) 54
    | .planks =>
      if v % 4 == 0 || (u + 6*(v/4)) % 12 == 0 then rgb 141 106 66 else rgb 194 158 102
    | .farmland => if face == .top && v%4 < 2 then rgb 108 75 46 else rgb 145 106 64
    | .obsidian => rgb (25+grain) 16 (39+grain)
    | .mossyCobble => if (u*5+v*2+u*v)%9 < 4 then rgb 64 (88+grain) 55 else rgb (82+grain) (86+grain) (78+grain)
    | .skeletonSpawner | .zombieSpawner | .spiderSpawner => if u%4 == 0 || v%4 == 0 then rgb 44 55 57 else rgb 13 22 23
    | .soulSand => rgb (70+grain) (52+grain) (43+grain)
    | .glowstone => if grain < 7 then rgb 122 88 43 else rgb (209+grain) (162+grain) (82+grain*2)
    | .netherrack => rgb (89+grain*2) (37+grain) (38+grain)
    | .gravel => rgb (107+grain) (102+grain) (101+grain)
    | .ice => rgb (133+grain) (172+grain) (217+grain)
    | .lava | .lavaFlow .. => rgb 255 (91+grain*5) 16
    | .ironBlock | .goldBlock | .diamondBlock =>
      let metal := if block == .ironBlock then rgb 218 220 221 else if block == .goldBlock then rgb 245 211 55 else rgb 75 223 216
      shade metal (if u == 0 || v == 0 then 110 else if u == 11 || v == 11 then 71 else 96 + (u+v)/5)
    | .lapisOre | .ironOre | .coalOre | .redstoneOre | .goldOre | .diamondOre =>
      if (u+2*v)%9 ≤ 2 && (v+u/3)%4 < 2 then
        if block == .lapisOre then rgb 43 77 158 else if block == .ironOre then rgb 190 144 111 else if block == .goldOre then rgb 241 210 71 else if block == .diamondOre then rgb 86 221 218 else if block == .redstoneOre then rgb 207 23 26 else rgb 42 44 46
      else if grain < 9 then rgb 118 120 119 else rgb 144 146 143
    | .dispenser =>
      if face == .right && (u == 5 || u == 6) && 4 ≤ v && v ≤ 7 then rgb 37 37 36
      else if grain < 9 then rgb 104 105 103 else rgb 135 136 134
    | .furnace =>
      if face == .right && v > 5 && v < 10 && u > 1 && u < 10 then rgb 36 35 34
      else if face == .right && v == 4 && u > 2 && u < 9 then rgb 63 62 60
      else if v == 6 || (u+2*v)%13 < 2 then rgb 108 110 107 else rgb 142 144 140
    | .water | .flowing .. =>
      if (2*u+v+(u/4)*3)%11 < 2 then rgb 77 157 213 else rgb 43 115 182
    | .chest =>
      if face == .right && (u == 5 || u == 6) && 2 ≤ v && v ≤ 5 then rgb 176 173 162
      else if u == 0 || u == 11 || v == 0 || v == 11 || (face != .top && v == 4) then rgb 81 58 30
      else if v%4 == 2 && (u+v)%5 < 3 then rgb 146 105 44 else rgb 171 124 52
    | .snowLayer _ => rgb 240 245 248
    | .flora f => if f.id == 86 then rgb 215 133 36 else if f.id == 38 then rgb 201 44 52 else rgb 90 143 49
    | .bedrock => if grain < 11 then rgb 74 78 80 else rgb 102 103 98
    | .sand => if grain < 5 then rgb 205 192 145 else rgb (219+grain/3) (207+grain/3) (160+grain/2)
    | .sandstone =>
      if face == .top then rgb (214+grain/3) (201+grain/3) (154+grain/2)
      else if v == 2 || v == 9 then rgb 186 170 120 else rgb (210+grain/3) (196+grain/3) (148+grain/2)
    | .glass => if u == 0 || v == 0 || u == 11 || v == 11 then rgb 216 236 240 else
        if u == v + 2 || u == v + 3 then rgb 240 250 252 else rgb 190 220 228
    | .bricks =>
      let row := v / 3
      let mortar := v % 3 == 2 || (u + 3*(row%2)) % 6 == 5
      if mortar then rgb 168 160 150 else rgb (150+grain) (74+grain/2) (60+grain/2)
    | .clay => rgb (156+grain/2) (161+grain/2) (176+grain/2)
    | .wool => if (u+2*v)%5 == 0 || (2*u+v)%7 == 3 then rgb 214 214 210 else rgb (232+grain/3) (232+grain/3) (228+grain/3)
  let light := match face with | .top => 100 | .left => 87 | .right => 68
  return shade c (tint*light/100)

def blockTextureIndex : Block → Nat
  | .air => 0 | .grass => 1 | .dirt => 2 | .stone => 3
  | .wood => 4 | .leaves => 5 | .planks => 6 | .bedrock => 7 | .chest => 8 | .water | .flowing .. => 9 | .ironOre => 10 | .coalOre => 11 | .furnace => 12 | .farmland => 13 | .redstoneOre => 14 | .cobble => 15 | .goldOre => 16 | .workbench => 17 | .diamondOre => 18
  | .ironBlock => 19 | .goldBlock => 20 | .diamondBlock => 21
  | .obsidian => 22 | .netherrack => 23 | .gravel => 24 | .lava | .lavaFlow .. => 25
  | .mossyCobble => 28 | .skeletonSpawner | .zombieSpawner | .spiderSpawner => 29
  | .soulSand => 26 | .glowstone => 27
  | .sand => 30 | .sandstone => 31 | .glass => 32 | .bricks => 33 | .clay => 34 | .wool => 35 | .ice => 36 | .dispenser => 37 | .lapisOre => 38
  | .spruceWood => 39 | .birchWood => 40 | .spruceLeaves => 41 | .birchLeaves => 42
  | .snowLayer _ => 43 + Flora.all.length
  | .flora f => 43 + Flora.all.idxOf f
  | .fire => 44 + Flora.all.length

private def faceId : Face → Nat
  | .top => 0 | .left => 1 | .right => 2

private def atlas : Array RGB := Id.run do
  let mut out := #[]
  for b in [Block.air, .grass, .dirt, .stone, .wood, .leaves, .planks, .bedrock, .chest, .water, .ironOre, .coalOre, .furnace, .farmland, .redstoneOre, .cobble, .goldOre, .workbench, .diamondOre, .ironBlock, .goldBlock, .diamondBlock, .obsidian, .netherrack, .gravel, .lava, .soulSand, .glowstone, .mossyCobble, .skeletonSpawner, .sand, .sandstone, .glass, .bricks, .clay, .wool, .ice, .dispenser, .lapisOre, .spruceWood, .birchWood, .spruceLeaves, .birchLeaves] ++ Flora.all.map Block.flora ++ [.snowLayer 0, .fire] do
    for f in [Face.top, .left, .right] do
      for v in [0:12] do
        for u in [0:12] do
          out := out.push (pigment b f u v)
  return out

def blockTexel (b : Block) (f : Face) (u v : Nat) : RGB :=
  atlas[(3*blockTextureIndex b + faceId f)*144 + (v%12)*12 + u%12]?.getD (rgb 0 0 0)

private def facePixels (buf : ByteArray) (cx cy : Int) (b : Block) (f : Face)
    (mirror foreground : Bool) : ByteArray := Id.run do
  let base := (3*blockTextureIndex b + faceId f)*144
  let mut out := buf
  for v in [0:12] do
    for u in [0:12] do
      let col := atlas[base + v*12 + (if mirror then 11-u else u)]?.getD (rgb 0 0 0)
      let (x,y) : Int × Int := match f with
        | .top => (cx + u - v, cy - 6 + (u+v)/2)
        | .left => (cx - 12 + u, cy + u/2 + v)
        | .right => (cx + u, cy + (11-u)/2 + v)

      if foreground && 165 ≤ x && x ≤ 219 && 65 ≤ y && y ≤ 117 then
        let ex := x-192
        let ey := y-91
        let radius := ex*ex*2 + ey*ey
        if radius < 395 || (radius < 615 && (x+y)%3 != 0) then continue
      out := pixel out x y col
  return out

def skinTexel (skin : ByteArray) (u v : Nat) : RGB :=
  let ix := (64*(v%32)+u%64)*4
  ⟨skin[ix]?.getD 128, skin[ix+1]?.getD 128, skin[ix+2]?.getD 128⟩

private def skinPart (buf : ByteArray) (skin : ByteArray) (x y : Int)
    (u v width height : Nat) (mirrored : Bool := false) (light : Nat := 100) : ByteArray := Id.run do
  let mut out := buf
  for iy in [0:height] do
    for ix in [0:width] do
      let sx := u + (if mirrored then width-1-ix else ix)
      out := pixel out (x+ix) (y+iy) (shade (skinTexel skin sx (v+iy)) light)
  return out

private def avatar (buf : ByteArray) (cx feet : Int) (skin : ByteArray) : ByteArray := Id.run do
  let mut out := rect buf (cx-7) (feet-1) 14 2 (rgb 68 91 55)
  out := skinPart out skin (cx-4) (feet-12) 4 20 4 12
  out := skinPart out skin cx (feet-12) 4 20 4 12 true 91
  out := skinPart out skin (cx-8) (feet-24) 44 20 4 12
  out := skinPart out skin (cx+4) (feet-24) 44 20 4 12 true 82
  out := skinPart out skin (cx-4) (feet-24) 20 20 8 12
  out := skinPart out skin (cx-3) (feet-33) 8 0 8 2 false 119
  out := skinPart out skin (cx+4) (feet-32) 0 8 2 8 false 77
  out := skinPart out skin (cx-4) (feet-32) 8 8 8 8
  if skin.size == 64*32*4 then
    for v in [0:8] do
      for u in [0:8] do
        let i := ((v+8)*64+u+40)*4
        if skin.get! (i+3) > 127 then
          out := pixel out (cx-4+u) (feet-32+v) (skinTexel skin (u+40) (v+8))
  return out

def render (w : World) (player _target : Pos) (skin : ByteArray) : ByteArray := Id.run do
  let mut out := background
  for ix in [0:13] do
    for iz in [0:13] do
      let dx : Int := (ix : Int) - 6
      let dz : Int := (iz : Int) - 6
      for level in [0:13] do
        let dy : Int := (level : Int) - 4
        let p : Pos := ⟨player.x + dx, player.y + dy, player.z + dz⟩
        let block := w.get p
        let (cx,cy) := project dx (dy+1) dz
        if block != .air then
          let mirror := (p.x*5 + p.y*3 + p.z) % 2 == 1
          let foreground := ix > 6 || (ix == 6 && (iz > 6 || (iz == 6 && dy > 0)))
          if iz == 12 || (w.get {p with z := p.z+1}).passable then
            out := facePixels out cx cy block .left mirror foreground
          if ix == 12 || (w.get {p with x := p.x+1}).passable then
            out := facePixels out cx cy block .right mirror foreground
          if level == 12 || (w.get {p with y := p.y+1}).passable then
            out := facePixels out cx cy block .top mirror foreground
        if dx == 0 && dy == 0 && dz == 0 then
          out := avatar out cx (cy+12) skin
  return out

end Voxel
