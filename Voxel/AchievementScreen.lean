import Voxel.AchievementMap
import Voxel.NativeCanvas
import Voxel.Workbench

namespace Voxel.Native.AchievementScreen
open Geometry AchievementMap

private def frameRow := bandRow + 128
private def fontRow := frameRow + 256
private def pixelRegion (x y w h : Nat) : RectUV :=
  ⟨x.toFloat/256,y.toFloat/256,(x+w).toFloat/256,(y+h).toFloat/256⟩

private def colors : Array Nat := #[0xffffff,0xffff80,0x808080,0x808040,0xa0a0a0,0x705050,0x9090ff,0x404040,0xe0e0e0,0xffffa0]
private def rgba (b : ByteArray) (color : Nat) (alpha : UInt8) : ByteArray :=
  (((b.push (color/65536).toUInt8).push (color/256).toUInt8).push color.toUInt8).push alpha

private def offlineFrame : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (256*256*4)
  for y in [:256] do
    for x in [:256] do
      let node := y ≥ 202 && y < 228 && x < 52
      let edge := if node then min (min (x%26) (25-x%26)) (min (y-202) (227-y)) else
        min (min x (255-x)) (min y (201-y))
      let hole := 16 ≤ x && x < 240 && 17 ≤ y && y < 172
      let c := if edge == 0 then 0x161616 else if edge == 1 then 0xe3e3e3 else
        if node && x ≥ 26 then 0xc89e30 else if node then 0x888888 else 0xc6c6c6
      b := rgba b c (if (y < 202 && !hole) || node then 255 else 0)
  return b

def sheet : ByteArray := Id.run do
  let mut b := offlineFrame
  for y in [:240] do
    for x in [:256] do
      let color := colors[(y/48)*2+x/128]?.getD 0xffffff
      let ch := Char.ofNat (32+(y%48/8)*16+x%128/8)
      b := rgba b color (glyphAlpha ch (x%8) (y%8))
  for x in [:256] do
    let c := (#[0x000000,0x707070,0x00ff00,0x00ff00,0x000000] : Array Nat)[x]?.getD 0
    b := rgba b c (if x == 3 then 130 else if x == 4 then 192 else 255)
  for y in [:40] do
    for x in [:256] do
      let k := y%20
      let normal := if x == 0 || x == 199 || k == 0 || k == 19 then 0x161616
        else if k == 1 || x == 1 then 0xa0a0a0 else if k == 18 then 0x404040 else 0x707070
      b := rgba b (if y ≥ 20 then normal+0x101028 else normal) 255
  return b

private def solid (n : Nat) := region n (fontRow+240) 1 1

private def textWidth (s : String) := s.toList.foldl (fun n ch => n + badgeAdvance ch) 0

private def text (v : Canvas) (b : ByteArray) (x y : Float) (s : String) (color : Nat) (light : Float := 1) : ByteArray := Id.run do
  let mut b := b
  let mut left := x
  for ch in s.toList do
    let i := ch.toNat-32
    if ch != ' ' && i < 96 then
      b := patch v b (left,y) (left+8,y) (left+8,y+8) (left,y+8) (pixelRegion (color%2*128+i%16*8) (fontRow+color/2*48+i/16*8) 8 8) light
    left := left+(badgeAdvance ch).toFloat
  return b

private def shadowText (v : Canvas) (b : ByteArray) (x y : Float) (s : String) (color : Nat) :=
  text v (text v b (x+1) (y+1) s color 0.25) x y s color

private def wrap (s : String) (width : Nat) : List String := Id.run do
  let mut rows := #[]
  let mut line := ""
  for w in s.splitOn " " do
    let both := if line.isEmpty then w else line ++ " " ++ w
    if !line.isEmpty && textWidth both > width then
      rows := rows.push line
      line := w
    else line := both
  return (rows.push line).toList

def origin (v : Canvas) : Float × Float := (((v.w-256)/2).floor,((v.h-202)/2).floor)

def doneHit (v : Canvas) (x y : Float) : Bool :=
  let a := (v.w/2).floor+24
  let b := (v.h/2).floor+74
  a ≤ x && x < a+80 && b ≤ y && y < b+20

private def float (x : Int) := x.toInt64.toFloat

private def clipped (v : Canvas) (b : ByteArray) (x y w h : Int) (uv : RectUV) (light : Float := 1) : ByteArray := Id.run do
  let l := max 16 x
  let t := max 17 y
  let r := min 240 (x+w)
  let d := min 172 (y+h)
  if r ≤ l || d ≤ t then return b
  let (ox,oy) := origin v
  let u := fun k => uv.u₀+(uv.u₁-uv.u₀)*float (k-x)/float w
  let z := fun k => uv.v₀+(uv.v₁-uv.v₀)*float (k-y)/float h
  return patch v b (ox+float l,oy+float t) (ox+float r,oy+float t)
    (ox+float r,oy+float d) (ox+float l,oy+float d) ⟨u l,z t,u r,z d⟩ light

private def terrainUV (id : Nat) : RectUV :=
  tile (match id with | 18 => .sand | 2 => .dirt | 50 => .diamondOre | 33 => .ironOre | 34 => .coalOre | _ => .stone) .top

private def drawNode (v : Canvas) (b : ByteArray) (n : Node) (p : Scroll)
    (earned : List String) (pulse : Bool) : ByteArray := Id.run do
  let (x,y) := position p n
  if !visible p n then return b
  let can := available earned n
  let frameLight := if earned.contains n.badge.id then 1 else if can then (if pulse then 0.8 else 0.6) else 0.3
  let mut b := clipped v b (x-2) (y-2) 26 26 (pixelRegion (if n.challenge then 26 else 0) (frameRow+202) 26 26) frameLight
  let light := if can then 1 else 0.1
  if n.itemTile.isSome then
    let uv := (itemSpriteUV n.badge.icon).getD (if n.badge.id == "inventory" || n.badge.id == "hunter" then
        region (if n.badge.id == "inventory" then 160 else 176) (bandRow-32) 16 16 else glyphUV (n.badge.title.toList.headD '?'))
    return clipped v b (x+3) (y+3) 16 16 uv light
  if n.badge.id == "rail" then
    let uv := (itemSpriteUV "carts:rail").getD (swatch 2)
    return clipped v b (x+3) (y+3) 16 16 uv light
  if let some block := Workbench.blockFor n.badge.icon then
    let (ox,oy) := origin v

    if x+3 ≥ 16 && x+19 ≤ 240 && y+3 ≥ 17 && y+19 ≤ 172 then
      let xx := ox+float x+11
      let yy := oy+float y+3
      let top := (xx,yy); let l := (xx-7,yy+3.5); let r := (xx+7,yy+3.5); let c := (xx,yy+7)
      b := patch v b top r c l (tile block .top) light
      b := patch v b l c (xx,yy+14) (xx-7,yy+10.5) (tile block .left) light
      return patch v b c r (xx+7,yy+10.5) (xx,yy+14) (tile block .right) light
    return clipped v b (x+3) (y+3) 16 16 (tile block .top) light
  return b

def draw (v : Canvas) (earned : List String) (p : Scroll)
    (mx my : Float) (now : Nat) : ByteArray := Id.run do
  let (ox,oy) := origin v
  let mut b := rect v ByteArray.empty 0 0 v.w v.h (solid 4)
  for cell in terrainCells p do
    b := clipped v b cell.x cell.y 16 16 (terrainUV cell.tile) (0.6-cell.depth.toFloat/25*0.3)
  let pulse := ((now%600).toFloat*(2*3.141592653589793/600)).sin > 0.6
  for n in nodes do
    if let some parent := nodes.find? (fun a => n.badge.parent == some a.badge.id) then
      let (x,y) := position p n
      let (u,z) := position p parent
      let color := solid (if earned.contains n.badge.id then 1 else if available earned n then (if pulse then 2 else 3) else 0)
      b := clipped v b (min x u+11) (y+11) ((x-u).natAbs+1) 1 color
      b := clipped v b (u+11) (min y z+11) 1 ((y-z).natAbs+1) color
  for n in nodes do
    b := drawNode v b n p earned pulse
  b := rect v b ox oy 256 202 (pixelRegion 0 frameRow 256 202)
  b := text v b (ox+15) (oy+5) "Milestones" 7
  let bx := (v.w/2).floor+24; let byPos := (v.h/2).floor+74
  let over := doneHit v mx my
  let row := fontRow+241+(if over then 20 else 0)
  b := rect v b bx byPos 40 20 (pixelRegion 0 row 40 20)
  b := rect v b (bx+40) byPos 40 20 (pixelRegion 160 row 40 20)
  b := shadowText v b (bx+40-((textWidth "Done")/2).toFloat) (byPos+6) "Done" (if over then 9 else 8)
  if let some n := hover p (mx-ox).floor.toInt64.toInt (my-oy).floor.toInt64.toInt then
    let x := mx+12; let y := my-4
    let can := available earned n
    let taken := can && earned.contains n.badge.id
    let width := max 120 (textWidth n.badge.title)
    let rows := wrap (tooltip earned n) width
    let h := rows.length*8+(if taken then 12 else 0)
    b := rect v b (x-3) (y-3) (width+6).toFloat (h+18).toFloat (solid 4)
    b := shadowText v b x y n.badge.title (if can then (if n.challenge then 1 else 0) else (if n.challenge then 3 else 2))
    for (line,i) in rows.zipIdx do b := text v b x (y+12+8*i.toFloat) line (if can then 4 else 5)
    if taken then b := shadowText v b x (y+h.toFloat+4) "Complete" 6
  return b

end Voxel.Native.AchievementScreen
