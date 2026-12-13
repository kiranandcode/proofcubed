import Voxel.OffRail
import Voxel.RailLogic

namespace Voxel.CartMotion
open Rails

private def blocks (n : Int) := n.toInt64.toFloat / 1000
private def milli (v : Float) := (v*1000).round.toInt64.toInt
private def grid (v : Float) := v.floor.toInt64.toInt

structure Box where
  x₀ : Float
  x₁ : Float
  y₀ : Float
  y₁ : Float
  z₀ : Float
  z₁ : Float
  deriving Inhabited

def bounds (m : CartKinematics) : Box :=
  ⟨m.x-0.49,m.x+0.49,m.y-0.35,m.y+0.35,m.z-0.49,m.z+0.49⟩

def Box.overlaps (a b : Box) : Bool :=
  a.x₀ < b.x₁ && b.x₀ < a.x₁ && a.y₀ < b.y₁ && b.y₀ < a.y₁ && a.z₀ < b.z₁ && b.z₀ < a.z₁

def Box.cells (b : Box) : List Pos :=
  let span := fun (lo hi : Float) => (List.range (grid hi - grid lo + 1).toNat).map (fun (i : Nat) => grid lo + (i : Int))
  (span b.x₀ b.x₁).flatMap fun x =>
    (span b.y₀ b.y₁).flatMap fun y =>
      (span b.z₀ b.z₁).filterMap fun z =>
        let cube : Box := ⟨x.toInt64.toFloat,(x+1).toInt64.toFloat,y.toInt64.toFloat,
          (y+1).toInt64.toFloat,z.toInt64.toFloat,(z+1).toInt64.toFloat⟩
        if b.overlaps cube then some ⟨x,y,z⟩ else none

private def tangent (t : Layout) (c : Cart) : Float × Float :=
  let (ix,iz) := c.entry.delta
  let (ox,oz) := (c.exit t).delta
  let phase := (min c.phase 1000).toFloat / 1000
  let dx := ox.toInt64.toFloat*phase - ix.toInt64.toFloat*(1-phase)
  let dz := oz.toInt64.toFloat*phase - iz.toInt64.toFloat*(1-phase)
  let length := max 0.0001 (dx*dx+dz*dz).sqrt
  (dx/length,dz/length)

def state (t : Layout) (c : Cart) : CartKinematics := Id.run do
  if let some m := c.betaMotion then return m
  let (x,z) := c.xy t
  let y := blocks (c.height t) + 0.35
  if let some free := c.freeMotion then
    return ⟨blocks x,y,blocks z,blocks free.vx,blocks free.vz,blocks free.vy⟩
  let (dx,dz) := tangent t c
  return ⟨blocks x,y,blocks z,blocks c.speed*dx,blocks c.speed*dz,0⟩

def saveVelocity (t : Layout) (c : Cart) (m : CartKinematics) : Cart :=
  if let some f := c.freeMotion then
    let cap := fun v => max (-400) (min 400 (milli v))
    {c with betaMotion := none,freeMotion := some {f with vx := cap m.vx,vz := cap m.vz}}
  else
    let (dx,dz) := tangent t c
    {c with speed := max (-300) (min 300 (milli (dx*m.vx+dz*m.vz))), betaMotion := none}

private def loose (m : CartKinematics) (grounded : Bool) : Cart :=
  let x := milli m.x
  let y := milli (m.y-0.35)
  let z := milli m.z
  let cap := fun v => max (-400) (min 400 (milli v))
  let motion : FreeMotion := {
    x := x%1000, y := y%1000, z := z%1000, vx := cap m.vx, vz := cap m.vz
    vy := max (-800) (min 800 (milli m.vy)), grounded }
  {cell := ⟨x/1000,y/1000,z/1000⟩,freeMotion := some motion}

def fromDisk (t : Layout) (m : CartKinematics) (grounded : Bool) : Cart := Id.run do
  let base := loose m grounded
  let some p := RailLogic.find t base.cell | return base
  let (a,b) := ports t p
  let nearest := ((List.range 41).map fun i => ({cell := p,entry := a,phase := i*25} : Cart)).foldl
    (fun best c =>
      let dist : Cart → Int := fun v =>
        let (x,z) := v.xy t
        (x-milli m.x)^2+(z-milli m.z)^2
      if dist c < dist best then c else best) {cell := p,entry := a}
  let (dx,dz) := tangent t nearest
  let cart := if dx*m.vx+dz*m.vz < 0 then {nearest with entry := b,phase := 1000-nearest.phase} else nearest
  return saveVelocity t cart m

def release (t : Layout) (c : Cart) : Cart := OffRail.detach t {c with betaMotion := none}

private def touches (t : Layout) (bodies : Array Box) (c : Cart) :=
  let hull := bounds (state t c)
  bodies.any hull.overlaps

private def onTrack (t : Layout) (power : Redstone.Circuit) (w : World) (bodies : Array Box)
    (c : Cart) (mounted : Bool) (input : Int) : Cart := Id.run do
  let c := {c with betaMotion := none}
  let hot := t.isPoweredRail c.cell && RailPower.energized t power c.cell
  let brake := t.isPoweredRail c.cell && !hot
  let mut drive := engineSpeed t c (if mounted then input else 0)
  if let some e := c.engine then
    let (dx,dz) := tangent t c
    if e.fuel > 0 then
      let thrust := e.pushX*dx+e.pushZ*dz
      drive := drive + (if thrust > 0 then 8 else if thrust < 0 then -8 else 0)
  if hot then
    let launch := if c.speed != 0 then c.speed.sign else if normalCube (w.get (c.entry.move c.cell)) then 1
      else if normalCube (w.get ((c.exit t).move c.cell)) then -1 else input.sign
    drive := drive + 16*launch
  if brake then drive := drive.tdiv 2
  let active := c.engine.any fun e => e.fuel > 0 && e.pushX*e.pushX+e.pushZ*e.pushZ > 0.0001
  let c := {c with engine := c.engine.map (fun e => FurnaceCart.consume e active)}
  let forward := if drive < 0 then c.flip t else c
  if forward.phase + drive.natAbs ≥ 1000 && !linked t c.cell (forward.exit t) then
    let free := OffRail.leaveEnd t w mounted c forward drive
    if free.freeMotion.isSome && !touches t bodies free then return free
  return driveAtSpeed t w (touches t bodies) c drive

def tickWithContact (t : Layout) (board : Redstone.Circuit) (w : World) (peers : Array CartKinematics)
    (c : Cart) (mounted : Bool) (input : Int) (living : Array Box := #[]) : Cart × CartKinematics := Id.run do
  let bodies := peers.map bounds ++ living
  let next := if let some m := c.freeMotion then Id.run do
    let free := OffRail.tick w c m mounted
    if touches t bodies free then return saveVelocity t c {state t c with vx := 0,vz := 0}
    let landed := fromDisk t (state t free) (free.freeMotion.any (·.grounded))
    if landed.freeMotion.isNone && (state t landed).y ≤ (state t free).y+0.15 &&
        (state t free).y ≤ (state t landed).y+0.2 then
      return {c with
        cell := landed.cell, phase := landed.phase, entry := landed.entry, speed := landed.speed
        freeMotion := none, betaMotion := none}
    return free
  else if !t.has c.cell then release t c else onTrack t board w bodies c mounted input
  return (next,state t next)

def tick (t : Layout) (board : Redstone.Circuit) (w : World) (peers : Array CartKinematics)
    (c : Cart) (mounted : Bool) (input : Int) (living : Array Box := #[]) : Cart :=
  (tickWithContact t board w peers c mounted input living).1

def collide (t : Layout) (fleet : Array Cart) (index : Nat) (_ : Float) : Array Cart := Id.run do
  let mut fleet := fleet
  for j in [:fleet.size] do
    if j == index then continue
    let some a := fleet[index]? | break
    let b := fleet[j]!
    let u := state t a
    let v := state t b
    let x := v.x-u.x
    let z := v.z-u.z
    let d := (x*x+z*z).sqrt
    if d < 0.001 || d > 1.03 || (u.y-v.y).abs > 0.7 then continue
    let nx := x/d
    let nz := z/d
    let closing := (u.vx-v.vx)*nx+(u.vz-v.vz)*nz
    let impulse := max 0 (closing*0.6) + max 0 (0.98-d)*0.05
    let mass := fun (c : Cart) => if c.engine.isSome then (2 : Float) else 1
    let share := fun c => impulse * 2 * mass c / (mass a + mass b)
    fleet := fleet.set! index (saveVelocity t a {u with vx := u.vx-nx*share b,vz := u.vz-nz*share b})
    fleet := fleet.set! j (saveVelocity t b {v with vx := v.vx+nx*share a,vz := v.vz+nz*share a})
  return fleet

end Voxel.CartMotion
