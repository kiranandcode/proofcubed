import Voxel.Physics
import Lean.Data.Json.FromToJson.Basic

namespace Voxel.LivingImpact
open Lean Physics

structure Window where
  ticks : Nat
  lastDamage : Nat
  deriving Repr, BEq, Inhabited, ToJson, FromJson

inductive Response
  | full
  | extra (amount : Nat)
  | blocked
  deriving Repr, BEq

def response (clock : Option Window) (legacyHurt damage : Nat) : Response :=
  match clock with
  | none => if legacyHurt > 0 then .blocked else .full
  | some w => if w.ticks ≤ 10 then .full else
      if w.lastDamage < damage then .extra (damage-w.lastDamage) else .blocked

theorem protected_differential (w : Window) (n legacy : Nat)
    (protectedTime : 10 < w.ticks) (larger : w.lastDamage < n) :
    response (some w) legacy n = .extra (n-w.lastDamage) ∧
    w.lastDamage+(n-w.lastDamage) = n := by simp [response, Nat.not_le.mpr protectedTime, larger]; omega

theorem protected_reject (w : Window) (n legacy : Nat) (protectedTime : 10 < w.ticks)
    (weaker : n ≤ w.lastDamage) : response (some w) legacy n = .blocked := by
  simp [response,Nat.not_le.mpr protectedTime,Nat.not_lt.mpr weaker]

def clock (time : Nat) : Bool := time%5 == 0 || time%5 == 3

def advance (time : Nat) (w : Window) : Window :=
  if clock time then {w with ticks := w.ticks-1} else w

def horizontal (dx dz fallbackX fallbackZ : Int) : Int × Int :=
  let (x,z) := if dx*dx+dz*dz < 100 then (fallbackX,fallbackZ) else (dx,dz)
  let x := x.toInt64.toFloat/1000
  let z := z.toInt64.toFloat/1000
  let length := (x*x+z*z).sqrt.toFloat32.toFloat
  if length == 0 then (0,400000) else
    ((400000.0059604645*x/length).round.toInt64.toInt,(400000.0059604645*z/length).round.toInt64.toInt)

def vertical (vy : Int) : Int := min 8000 (vy.tdiv 2+8000)
theorem vertical_capped (vy : Int) : vertical vy ≤ 8000 := Int.min_le_left _ _

structure Camera where
  remaining : Nat := 0
  headingMicros : Int := 0
  deriving BEq, Inhabited, ToJson, FromJson

def Camera.heading (c : Camera) : Float := c.headingMicros.toInt64.toFloat/1000000

def Camera.start (victim : Body) (yaw : Int) (source : Option Body) (salt : Nat) : Camera :=
  let heading := match source with
    | some a => (Float.atan2 (a.z-victim.z).toInt64.toFloat (a.x-victim.x).toInt64.toFloat)
                  *180/3.1415927410125732 - yaw.toInt64.toFloat
    | none => if salt%2 == 0 then 0 else 180
  ⟨25,(heading*1000000).round.toInt64.toInt⟩

def Camera.step (c : Camera) : Camera := {c with remaining := c.remaining-1}

def Camera.roll (c : Camera) (elapsedMs : Nat) : Float :=
  let left := 20*c.remaining-elapsedMs
  if left == 0 then 0 else
    let t := (min 500 left).toFloat.toFloat32/500
    let radians := t*t*t*t*3.1415927
    let index := (radians*10430.378).toUInt32.toNat%65536
    14*(index.toFloat*6.283185307179586/65536).sin.toFloat32.toFloat

theorem Camera.finished (c : Camera) (elapsed : Nat) (done : c.remaining = 0) :
    c.roll elapsed = 0 := by simp [Camera.roll,done]

end Voxel.LivingImpact
