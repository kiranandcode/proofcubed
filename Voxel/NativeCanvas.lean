import Voxel.Geometry

namespace Voxel.Native
open Geometry

structure Canvas where
  w : Float
  h : Float := 240

def Canvas.pos (v : Canvas) (x y : Float) : Vec3 := ⟨2*x/v.w-1, 1-2*y/v.h, 0⟩
abbrev XY := Float × Float

def patch (v : Canvas) (buf : ByteArray) (a b c d : XY) (tex : RectUV) (light : Float := 1) : ByteArray :=
  quad buf (v.pos a.1 a.2) (v.pos b.1 b.2) (v.pos c.1 c.2) (v.pos d.1 d.2) tex light

def rect (v : Canvas) (buf : ByteArray) (x y w h : Float) (tex : RectUV) : ByteArray :=
  patch v buf (x,y) (x+w,y) (x+w,y+h) (x,y+h) tex

def label (v : Canvas) (buf : ByteArray) (x y : Float) (s : String) (scale : Float := 0.8) (light : Float := 1) : ByteArray := Id.run do
  let mut out := buf
  let mut left := x
  for ch in s.toList do
    if ch != ' ' then out := patch v out (left,y) (left+5*scale,y) (left+5*scale,y+7*scale) (left,y+7*scale) (glyphUV ch) light
    left := left + 6*scale
  return out

def icon (v : Canvas) (buf : ByteArray) (x y : Float) (b : Block) : ByteArray := Id.run do
  let a := (x,y); let l := (x-7,y+3.5); let r := (x+7,y+3.5); let c := (x,y+7)
  let out := patch v buf a r c l (tile b .top)
  let out := patch v out l c (x,y+14) (x-7,y+10.5) (tile b .left)
  return patch v out c r (x+7,y+10.5) (x,y+14) (tile b .right)

end Voxel.Native
