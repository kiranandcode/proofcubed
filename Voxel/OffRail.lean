import Voxel.RailPower

namespace Voxel.OffRail
open Rails

private def atPosition (c : Cart) (m : FreeMotion) (x y z : Int) : Cart :=
  {c with cell := ⟨x/1000,y/1000,z/1000⟩,speed := 0,
          betaMotion := none, freeMotion := some {m with x := x%1000,y := y%1000,z := z%1000}}

@[simp] private theorem atPosition_xy (c : Cart) (m : FreeMotion) (x y z : Int) (t : Layout) :
    (atPosition c m x y z).xy t = (x,z) := by
  simp only [atPosition,Cart.xy]
  congr 1 <;> omega

@[simp] private theorem atPosition_height (c : Cart) (m : FreeMotion) (x y z : Int) (t : Layout) :
    (atPosition c m x y z).height t = y := by
  simp only [atPosition,Cart.height]
  omega

def detach (t : Layout) (c : Cart) : Cart :=
  let (x,z) := c.xy t
  let exit := if c.speed < 0 then c.entry else c.exit t
  let (dx,dz) := exit.delta
  let speed := (c.speed.natAbs : Int)*5/2
  atPosition {c with entry := exit.opposite}
    {x := 0,y := 0,z := 0,vx := dx*speed,vz := dz*speed} x (c.height t) z

def leaveEnd (t : Layout) (w : World) (rider : Bool) (origin endpoint : Cart) (speed : Int) : Cart := Id.run do
  let out := endpoint.exit t
  let (dx,dz) := out.delta
  let edge := {endpoint with phase := 1000,speed := (speed.natAbs : Int)}
  let loose := detach t edge
  let some motion := loose.freeMotion | return endpoint
  let (x,z) := edge.xy t
  let phase := if speed < 0 then 1000-origin.phase else origin.phase
  let extra : Int := max 1 (phase+speed.natAbs-1000)
  let trial := atPosition loose motion (x+dx*extra) (edge.height t) (z+dz*extra)
  let (nx,nz) := trial.xy t
  let ny := trial.height t
  if Physics.clearVolume w (nx-490) (nx+490) ny (ny+700) (nz-490) (nz+490) &&
      (!rider || Physics.canOccupy w (trial.seat t)) then return trial
  return endpoint

private def airDrag (v : Int) : Int := v.sign*((v.natAbs*95+50)/100 : Nat)

private def clear (w : World) (rider : Bool) (x y z : Int) : Bool :=
  Physics.clearVolume w (x-490) (x+490) y (y+700) (z-490) (z+490) &&
    (!rider || Physics.canOccupy w {x,y := y+250,z})

private def clip (legal : Int → Bool) (lo hi velocity : Int) : Int :=
  if velocity == 0 then 0 else if legal velocity then velocity else
    let edge := if velocity > 0 then (-hi)%1000 else -(lo%1000)
    if edge.natAbs ≤ velocity.natAbs && legal edge then edge else 0

private theorem clip_legal (legal : Int → Bool) (lo hi v : Int) (here : legal 0 = true) :
    legal (clip legal lo hi v) = true := by
  unfold clip
  dsimp only
  repeat' split
  all_goals simp_all

def tick (w : World) (c : Cart) (m : FreeMotion) (rider : Bool) : Cart :=
  let x := c.cell.x*1000+m.x
  let y := c.cell.y*1000+m.y
  let z := c.cell.z*1000+m.z
  let slow := fun (v : Int) => if m.grounded then v.tdiv 2 else v
  let vx := slow (max (-400) (min 400 m.vx))
  let vy := slow (m.vy-40)
  let vz := slow (max (-400) (min 400 m.vz))
  let dy := clip (fun d => clear w rider x (y+d) z) y (y+700) vy
  let dx := clip (fun d => clear w rider (x+d) (y+dy) z) (x-490) (x+490) vx
  let dz := clip (fun d => clear w rider (x+dx) (y+dy) (z+d)) (z-490) (z+490) vz
  let grounded := dy != vy && vy < 0
  let speed := fun (wanted traveled : Int) => if wanted != traveled then 0 else if grounded then wanted else airDrag wanted
  atPosition c {m with grounded,vx := speed vx dx,vy := speed vy dy,vz := speed vz dz} (x+dx) (y+dy) (z+dz)

theorem tick_clear (w : World) (t : Layout) (c : Cart) (m : FreeMotion) (rider : Bool)
    (valid : clear w rider (c.cell.x*1000+m.x) (c.cell.y*1000+m.y) (c.cell.z*1000+m.z) = true) :
    let after := tick w c m rider
    clear w rider (after.xy t).1 (after.height t) (after.xy t).2 = true := by
  let x := c.cell.x*1000+m.x
  let y := c.cell.y*1000+m.y
  let z := c.cell.z*1000+m.z
  let slow := fun (v : Int) => if m.grounded then v.tdiv 2 else v
  let vy := slow (m.vy-40)
  let vx := slow (max (-400) (min 400 m.vx))
  let vz := slow (max (-400) (min 400 m.vz))
  let dy := clip (fun d => clear w rider x (y+d) z) y (y+700) vy
  have hy : clear w rider x (y+dy) z = true := clip_legal (fun d => clear w rider x (y+d) z) _ _ _ (by simpa [x,y,z] using valid)
  let dx := clip (fun d => clear w rider (x+d) (y+dy) z) (x-490) (x+490) vx
  have hx : clear w rider (x+dx) (y+dy) z = true := clip_legal (fun d => clear w rider (x+d) (y+dy) z) _ _ _ (by simpa using hy)
  have hz := clip_legal (fun d => clear w rider (x+dx) (y+dy) (z+d)) (z-490) (z+490) vz (by simpa using hx)
  simpa only [tick,atPosition_xy,atPosition_height] using hz

def reattach (t : Layout) (w : World) (c : Cart) (m : FreeMotion) : Option Cart := do
  let p ← ([c.cell,{c.cell with y := c.cell.y-1}].find? (t.has ·))
  let (x,z) := c.xy t
  let dirs := ports t p
  let dot := fun (d : Dir) => m.vx*d.delta.1 + m.vz*d.delta.2
  let out := if dot dirs.1 > dot dirs.2 then dirs.1 else dirs.2
  let entry := other dirs out
  let (dx,dz) := entry.delta
  let phase := max 0 (min 999 (500-(x-1000*p.x-500)*dx-(z-1000*p.z-500)*dz))
  let speed : Nat := min 160 ((dot out).natAbs*2/5)
  let next := {c with cell := p,betaMotion := none,freeMotion := none,phase := phase.toNat,entry,speed := speed}
  if (c.height t-next.height t).natAbs ≤ 200 && fits t w next then return next
  none

end Voxel.OffRail
