import Lean.Data.Json

namespace Voxel.GrazerGaze
open Lean

private def largeRemainder (magnitude : Float32) : Nat :=
  let bits := magnitude.toBits.toNat
  let significand := 2^23 + bits % 2^23
  (significand <<< (bits / 2^23 - 150)) % 360

def renderBodyDegrees (d : Float32) : Int :=
  if d.abs.toFloat ≤ 8589934592 then d.toFloat.round.toInt64.toInt else
  let r : Int := largeRemainder d.abs
  if d < 0 then -r else r

theorem renderBodyDegrees_large (d : Float32) (h : ¬ d.abs.toFloat ≤ 8589934592) :
    -360 < renderBodyDegrees d ∧ renderBodyDegrees d < 360 := by
  have bound : largeRemainder d.abs < 360 := Nat.mod_lt _ (by decide)
  simp only [renderBodyDegrees, ite_eq_right h]
  split <;> omega

structure Pose where

  pitch : Float32 := 0

  body : Float32 := 0

  lastX : Int := 0
  lastZ : Int := 0
  deriving Inhabited, Repr

instance : BEq Pose where
  beq a b := a.pitch.toBits == b.pitch.toBits && a.body.toBits == b.body.toBits &&
    a.lastX == b.lastX && a.lastZ == b.lastZ

instance : ToJson Pose := ⟨fun p => toJson #[toJson p.pitch.toBits.toNat,toJson p.body.toBits.toNat,
  toJson p.lastX,toJson p.lastZ]⟩
instance : FromJson Pose where
  fromJson? j := do
    let a : Array Json ← fromJson? j
    unless a.size == 4 do throw "Gaze pose needs four fields"
    let pitch : Nat ← fromJson? a[0]!
    let body : Nat ← fromJson? a[1]!
    unless pitch < 2^32 && body < 2^32 do throw "Gaze angle bits out of range"
    let pitch := Float32.ofBits pitch.toUInt32
    let body := Float32.ofBits body.toUInt32
    unless pitch.isFinite && body.isFinite do throw "Nonfinite gaze angle"
    return ⟨pitch, body, ← fromJson? a[2]!, ← fromJson? a[3]!⟩

inductive Kind where | pig | sheep | cow
  deriving Inhabited, BEq, Repr

namespace Spec

def wrap (d : Int) : Int := (d + 180000) % 360000 - 180000

def pitch (target : Int) : Int :=
  Neg.neg (if target > 40000 then 40000 else if target < -40000 then -40000 else target)

def clampOffset (e : Int) : Int := if e < -75000 then -75000 else if e ≥ 75000 then 75000 else e

def body (current yaw : Int) (heading : Option Int) : Int :=
  let h := current + ((wrap (heading.getD current - current) * 3) / 10)
  let e := clampOffset (wrap (yaw - h))
  if e > 50000 ∨ e < -50000 then yaw - e + e / 5 else yaw - e

theorem wrap_range (d : Int) : -180000 ≤ wrap d ∧ wrap d < 180000 := by
  unfold wrap; omega

theorem wrap_congr (d k : Int) : wrap (d + 360000*k) = wrap d := by
  unfold wrap; omega

theorem pitch_range (t : Int) : -40000 ≤ pitch t ∧ pitch t ≤ 40000 := by
  unfold pitch; split <;> (try split) <;> omega

theorem pitch_exact (t : Int) (h : -40000 ≤ t ∧ t ≤ 40000) : pitch t = -t := by
  unfold pitch; split <;> (try split) <;> omega

theorem body_offset (current yaw : Int) (heading : Option Int) :
    -75000 ≤ yaw - body current yaw heading ∧ yaw - body current yaw heading ≤ 75000 := by
  simp only [body, clampOffset]
  split <;> split <;> (try split) <;> omega

theorem body_follows (current yaw : Int) (heading : Option Int)
    (wide : 50000 < wrap (yaw - (current + ((wrap (heading.getD current - current) * 3) / 10)))) :
    yaw - body current yaw heading ≤ 60000 := by
  simp only [body, clampOffset]
  split <;> split <;> (try split) <;> omega

theorem body_still (current yaw : Int)
    (h : -50000 ≤ wrap (yaw - current) ∧ wrap (yaw - current) ≤ 50000) :
    ∃ k : Int, body current yaw none = current + 360000*k := by
  have z : wrap (current - current) = 0 := by unfold wrap; omega
  simp only [body, Option.getD, z, Int.zero_mul, Int.zero_ediv, Int.add_zero, clampOffset]
  unfold wrap at h ⊢
  refine ⟨(yaw - current + 180000) / 360000, ?_⟩
  split <;> (try split) <;> (try split) <;> omega

end Spec

private def milliDegrees (angle : Float32) : Int :=
  if !angle.isFinite then 0 else
  if angle.abs.toFloat ≤ 8589934592 then Spec.wrap ((angle.toFloat * 1000).round.toInt64.toInt)
  else Spec.wrap (1000 * renderBodyDegrees angle)

private def degrees (milli : Int) : Float32 := (milli.toInt64.toFloat / 1000).toFloat32

def pitch (kind : Kind) (watching : Bool) (x y z tx ty tz : Int) : Float32 :=
  if !watching then 0 else
  let dx := (tx-x).toInt64.toFloat
  let dz := (tz-z).toInt64.toFloat
  let eyeOffset : Int := if kind == .pig then 760 else 1100
  let dy := (ty-y-eyeOffset).toInt64.toFloat
  let angle := Float.atan2 dy (dx*dx + dz*dz).sqrt
  degrees (Spec.pitch ((angle * 57295.779513).round.toInt64.toInt))

def step (kind : Kind) (pose : Pose) (watching : Bool) (yaw : Float32) (x y z tx ty tz : Int) : Pose :=
  let dx := x - pose.lastX
  let dz := z - pose.lastZ
  let heading := if dx*dx + dz*dz ≤ 2500 then none else
    some ((Float.atan2 (-dx).toInt64.toFloat dz.toInt64.toFloat * 57295.779513).round.toInt64.toInt)
  let nextYaw := Spec.body (milliDegrees pose.body) (milliDegrees yaw) heading
  ⟨pitch kind watching x y z tx ty tz, degrees (Spec.wrap nextYaw), x, z⟩

def start (yaw : Float32) (x z : Int) : Pose := {body := yaw,lastX := x,lastZ := z}

def headAngles (pose : Pose) (yaw : Float32) : Float × Float :=
  let offset := Spec.wrap (milliDegrees yaw - milliDegrees pose.body)
  (offset.toInt64.toFloat / 57295.779513, pose.pitch.toFloat * 0.01745329252)

end Voxel.GrazerGaze
