import Voxel.Physics
import Voxel.Sight

namespace Voxel.ThrowMotion

def forwardVelocity (yaw pitch : Int) (angle radius liftA liftB : Float) : Int × Int × Int :=
  let (x,y,z) := Sight.rayDelta yaw pitch 6000
  let point := fun (n : Float) => n.round.toInt64.toInt
  let phi := angle*(2*3.141592653589793)
  (x+point (phi.cos*400*radius),y+2000+point (2000*(liftA-liftB)),z+point (phi.sin*400*radius))

def launch (yaw pitch : Int) (seed : UInt64) : Int × Int × Int :=
  let unit := fun (shift : Nat) => ((seed.toNat/2^shift)%65536).toFloat/65536
  forwardVelocity yaw pitch (unit 0) (unit 16) (unit 32) (unit 48)

structure Motion where
  x : Int
  y : Int
  z : Int
  vx : Int
  vy : Int
  vz : Int
  deriving Inhabited, BEq

private def furthest (clear : Int → Bool) (sign : Int) (lo : Nat) : Nat → Nat
  | 0 => lo
  | distance+1 =>
    let mid := distance/2+1
    if clear (sign*(lo+mid)) then furthest clear sign (lo+mid) (distance+1-mid)
    else furthest clear sign lo (mid-1)
termination_by remaining => remaining
decreasing_by all_goals omega

private def clip (clear : Int → Bool) (v : Int) : Int :=
  if clear v then v else v.sign * furthest clear v.sign 0 v.natAbs

private theorem furthest_clear (legal : Int → Bool) (sign : Int) (lo remaining : Nat)
    (safe : legal (sign*lo) = true) : legal (sign*furthest legal sign lo remaining) = true := by
  induction remaining using Nat.strongRecOn generalizing lo with
  | ind remaining ih =>
    cases remaining with
    | zero => simpa [furthest] using safe
    | succ distance =>
      rw [furthest]
      split
      · apply ih _ (by omega) _ (by assumption)
      · apply ih _ (by omega) _ safe

private theorem clip_clear (legal : Int → Bool) (v : Int) (safe : legal 0 = true) :
    legal (clip legal v) = true := by
  unfold clip
  split
  · assumption
  · exact furthest_clear legal v.sign 0 v.natAbs (by simpa using safe)

private def distance (v : Int) := v.sign*((v.natAbs+10)/20 : Nat)

def clear (w : World) (m : Motion) : Bool :=
  Physics.clearVolume w (m.x-125) (m.x+125) m.y (m.y+250) (m.z-125) (m.z+125)

private def swept (w : World) (m : Motion) (ax : Physics.Axis) (d : Int) : Bool :=
  let dx := if ax matches .x then d else 0
  let dy := if ax matches .y then d else 0
  let dz := if ax matches .z then d else 0
  Physics.clearVolume w (m.x-125+min 0 dx) (m.x+125+max 0 dx)
    (m.y+min 0 dy) (m.y+250+max 0 dy) (m.z-125+min 0 dz) (m.z+125+max 0 dz)

private def shifted (m : Motion) (ax : Physics.Axis) (d : Int) : Motion :=
  match ax with
  | .x => {m with x := m.x+d}
  | .y => {m with y := m.y+d}
  | .z => {m with z := m.z+d}

private def sweep (w : World) (m : Motion) (ax : Physics.Axis) (v : Int) : Motion :=
  shifted m ax (clip (swept w m ax) v)

private theorem shifted_clear (w : World) (m : Motion) (ax : Physics.Axis) (d : Int)
    (prism : swept w m ax d = true) : clear w (shifted m ax d) = true := by
  cases ax with
  | x =>
    apply @Physics.clearVolume_sub w
      (m.x-125 + min 0 d) (m.x + 125 + max 0 d)
      (m.y + min 0 (0 : Int)) (m.y + 250 + max 0 (0 : Int))
      (m.z-125 + min 0 (0 : Int)) (m.z + 125 + max 0 (0 : Int))
      (m.x + d - 125) (m.x + d + 125)
      (m.y) (m.y + 250)
      (m.z - 125) (m.z + 125)
      prism
    clear prism
    omega
  | y =>
    apply @Physics.clearVolume_sub w
      (m.x-125 + min 0 (0 : Int)) (m.x + 125 + max 0 (0 : Int))
      (m.y + min 0 d) (m.y + 250 + max 0 d)
      (m.z-125 + min 0 (0 : Int)) (m.z + 125 + max 0 (0 : Int))
      (m.x - 125) (m.x + 125)
      (m.y + d) (m.y + d + 250)
      (m.z - 125) (m.z + 125)
      prism
    clear prism
    omega
  | z =>
    apply @Physics.clearVolume_sub w
      (m.x-125 + min 0 (0 : Int)) (m.x + 125 + max 0 (0 : Int))
      (m.y + min 0 (0 : Int)) (m.y + 250 + max 0 (0 : Int))
      (m.z-125 + min 0 d) (m.z + 125 + max 0 d)
      (m.x - 125) (m.x + 125)
      (m.y) (m.y + 250)
      (m.z + d - 125) (m.z + d + 125)
      prism
    clear prism
    omega

private theorem sweep_clear (w : World) (m : Motion) (ax : Physics.Axis) (v : Int)
    (start : clear w m = true) : clear w (sweep w m ax v) = true := by
  have origin : swept w m ax 0 = true := by
    cases ax <;> unfold swept <;>
      simp only [ite_true,Bool.false_eq_true,ite_false,Int.min_self,Int.max_self,Int.add_zero] <;> exact start
  exact shifted_clear w m ax _ (clip_clear (swept w m ax) v origin)

private def impact (w : World) (start : Motion) (ax : Physics.Axis) (speed traveled : Int) : Bool :=
  traveled != distance speed || (speed.natAbs > 20*traveled.natAbs &&
    !(swept w start ax (traveled+speed.sign)))

def step (w : World) (m : Motion) : Motion :=
  let vx := max (-40000) (min 40000 m.vx)
  let vz := max (-40000) (min 40000 m.vz)
  let vy := max (-40000) (min 40000 (m.vy-800))
  let dx := distance vx; let dy := distance vy; let dz := distance vz
  let rise := sweep w m .y dy
  let side := sweep w rise .x dx
  let endPos := sweep w side .z dz
  let hitY := impact w m .y vy (rise.y-m.y)
  let grounded := hitY && vy < 0
  let drag : Int := if grounded then 588 else 980
  {endPos with vx := if impact w rise .x vx (side.x-rise.x) then 0 else (vx*drag).tdiv 1000,
               vy := if hitY then 0 else (vy*98).tdiv 100,
               vz := if impact w side .z vz (endPos.z-side.z) then 0 else (vz*drag).tdiv 1000}

theorem step_clear (w : World) (m : Motion) (start : clear w m = true) :
    clear w (step w m) = true := by
  let y := distance (max (-40000) (min 40000 (m.vy-800)))
  let x := distance (max (-40000) (min 40000 m.vx))
  let z := distance (max (-40000) (min 40000 m.vz))
  let up := sweep w m .y y
  let side := sweep w up .x x
  have hy := sweep_clear w m .y y start
  have hx := sweep_clear w up .x x hy
  change clear w (sweep w side .z z) = true
  exact sweep_clear w side .z z hx

end Voxel.ThrowMotion
