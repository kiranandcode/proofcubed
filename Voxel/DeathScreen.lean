import Voxel.NativeCanvas

namespace Voxel.Native.DeathScreen

open Geometry

inductive Choice where
  | respawn | saveQuit
  deriving DecidableEq

def Choice.next : Choice → Choice
  | .respawn => .saveQuit
  | .saveQuit => .respawn

theorem focus_round_trip (c : Choice) : c.next.next = c := by cases c <;> rfl

def camera (elapsedMs : Nat) : Float × Float :=
  let ticks := elapsedMs.toFloat/50
  let roll := 8000/(ticks+200)-40
  let divisor := 1+2*(1-500/(ticks+500))
  let halfFov := Float.atan (1/defaultFocal)
  (roll, 1/(halfFov/divisor).tan)

private def top (v : Canvas) (action : Choice) : Float :=
  v.h/4 + (if action == .respawn then 72 else 96)

private def buttonWidth (v : Canvas) : Float := min 200 (max 0 (v.w-8))

def hit (v : Canvas) (x y : Float) : Option Choice := Id.run do
  let w := buttonWidth v
  let left := (v.w-w)/2
  if x < left || x ≥ left+w then return none
  for choice in [Choice.respawn, .saveQuit] do
    if top v choice ≤ y && y < top v choice+20 then return some choice
  return none

private def centered (v : Canvas) (out : ByteArray) (s : String) (y scale : Float) : ByteArray :=
  let x := (v.w-(6*s.length.toFloat-1)*scale)/2
  let shadow := label v out (x+scale) (y+scale) s scale 0.18
  label v shadow x y s scale

def draw (v : Canvas) (focus : Choice) (saveFailed : Bool) : ByteArray := Id.run do
  let mut out := rect v ByteArray.empty 0 0 v.w v.h (region 255 96 1 16)
  out := centered v out "You died" 60 2
  if saveFailed then out := centered v out "Save failed. Try again." 93 1
  let w := buttonWidth v
  let x := (v.w-w)/2
  for choice in [Choice.respawn, .saveQuit] do
    let y := top v choice
    out := rect v out x y w 20 (swatch 20)
    out := rect v out (x+1) (y+1) (w-2) 18 (swatch 19)
    out := rect v out (x+1) (y+1) (w-3) 17 (swatch (if focus == choice then 12 else 17))
    out := rect v out (x+2) (y+2) (w-4) 15 (swatch (if focus == choice then 21 else 18))
    out := centered v out (if choice == .respawn then "Respawn" else "Save and Quit") (y+6) 1
  return out

end Voxel.Native.DeathScreen
