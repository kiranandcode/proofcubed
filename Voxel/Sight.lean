import Voxel.World

namespace Voxel.Sight

def blockReach : Nat := 4
def liquidReach : Nat := 5
def blockReachMm : Int := 1000 * (blockReach : Int)

abbrev Point := Int × Int × Int

def clear (w : World) (a b : Point) (stop : Rat := 1) (allowEndpoint : Bool := false) : Bool := Id.run do
  let (x,y,z) := a
  let (tx,ty,tz) := b
  let dx := tx-x; let dy := ty-y; let dz := tz-z
  let target : Pos := ⟨tx/1000,ty/1000,tz/1000⟩
  let mut p : Pos := ⟨x/1000,y/1000,z/1000⟩
  let budget := (p.x-target.x).natAbs+(p.y-target.y).natAbs+(p.z-target.z).natAbs+1
  let crossing := fun (origin cell goal delta : Int) =>
    if cell == goal then (2,1)
    else if delta > 0 then ((cell+1)*1000-origin,delta)
    else (origin-cell*1000,-delta)
  for _ in [:budget] do
    if allowEndpoint && p == target then return true
    if !(w.get p).passable then return false
    if p == target then return true
    let (nx,ax) := crossing x p.x target.x dx
    let (ny,ay) := crossing y p.y target.y dy
    let (nz,az) := crossing z p.z target.z dz
    if nx*ay ≤ ny*ax && nx*az ≤ nz*ax then
      if nx*stop.den > stop.num*ax then return true
      p := {p with x := p.x+dx.sign}
    else if ny*az ≤ nz*ay then
      if ny*stop.den > stop.num*ay then return true
      p := {p with y := p.y+dy.sign}
    else
      if nz*stop.den > stop.num*az then return true
      p := {p with z := p.z+dz.sign}
  return false

private def slab (origin delta lo hi : Int) : Option (Rat × Rat) :=
  if delta == 0 then
    if lo ≤ origin && origin < hi then some (0,1) else none
  else
    let a : Rat := (lo-origin : Int)/(delta : Rat)
    let b : Rat := (hi-origin : Int)/(delta : Rat)
    some (min a b,max a b)

def rayDelta (yaw pitch reach : Int) : Point :=
  let rad := fun (n : Int) => n.toInt64.toFloat*0.017453292519943295
  let a := rad (yaw%360); let p := rad (max (-85) (min 85 pitch))
  let scaled := fun (v : Float) => (reach.toInt64.toFloat*v).round.toInt64.toInt
  let dx := scaled (-a.sin*p.cos); let dy := scaled p.sin; let dz := scaled (a.cos*p.cos)
  (dx,dy,dz)

def boxEntry (eye delta lo hi : Point) : Option Rat := do
  let (x,y,z) := eye
  let (dx,dy,dz) := delta
  let (lx,hx) ← slab x dx lo.1 hi.1
  let (ly,hy) ← slab y dy lo.2.1 hi.2.1
  let (lz,hz) ← slab z dz lo.2.2 hi.2.2
  let enter := max 0 (max lx (max ly lz))
  if enter > min 1 (min hx (min hy hz)) then none else some enter

def hitBox (w : World) (eye : Point) (yaw pitch reach : Int) (lo hi : Point) : Option Rat := do
  let (x,y,z) := eye
  let (dx,dy,dz) := rayDelta yaw pitch reach
  let enter ← boxEntry eye (dx,dy,dz) lo hi
  if clear w eye (x+dx,y+dy,z+dz) enter then some enter else none

end Voxel.Sight
