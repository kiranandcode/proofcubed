import Voxel.Physics

namespace Voxel.Contact
open Physics

def overlap (a b : Body) : Bool :=
  (a.x-b.x).natAbs < 600 && (a.z-b.z).natAbs < 600 &&
    a.y < b.y+height && b.y < a.y+height

def knock (victim source : Body) (yaw : Int) : Body :=
  let dx := victim.x-source.x
  let dz := victim.z-source.z
  let length := Int.ofNat (dx*dx+dz*dz).toNat.sqrt
  let (vx,vz) := if length == 0 then
    let (x,z) := horizontal {forward := 1, yaw}
    (2*x,2*z)
    else (160*dx/length,160*dz/length)
  {victim with impulseX := vx, impulseZ := vz, vy := max victim.vy 3400, grounded := false}

private def splitAxis (w : World) (a b : Body) (xAxis : Bool) (sign : Int) : Body × Body :=
  let axis := if xAxis then Axis.x else Axis.z
  let coord := fun (c : Body) => if xAxis then c.x else c.z
  let dist := max 0 (2*radius - sign*(coord a-coord b))
  let b' := sweep w b axis (-sign*(dist/2))
  let a' := sweep w a axis (sign*(dist - (coord b-coord b')*sign))
  let left := max 0 (2*radius-sign*(coord a'-coord b'))
  (a',sweep w b' axis (-sign*left))

def solve (w : World) (oldA oldB a b : Body) : Body × Option Body := Id.run do
  let across := (a.x-b.x).natAbs < 600 && (a.z-b.z).natAbs < 600
  if across && oldA.y ≥ oldB.y+height && a.y < b.y+height then
    let top := {a with y := b.y+height, grounded := true, vy := 0}
    if canOccupy w top then return (top,some b)
  if across && oldB.y ≥ oldA.y+height && b.y < a.y+height then
    let top := {b with y := a.y+height, grounded := true, vy := 0}
    if canOccupy w top then return (a,some top)
  if !overlap a b then return (a,some b)
  let sx := if oldA.x < oldB.x then -1 else 1
  let sz := if oldA.z < oldB.z then -1 else 1
  let xFirst : Bool := (a.x-b.x).natAbs ≥ (a.z-b.z).natAbs
  for (xAxis,sign) in [(xFirst,if xFirst then sx else sz),(!xFirst,if xFirst then sz else sx)] do
    let (pa,pb) := splitAxis w a b xAxis sign
    if !overlap pa pb then return (pa,some pb)
  if !overlap oldA oldB && canOccupy w oldA && canOccupy w oldB then return (oldA,some oldB)
  return (a,none)

def resolve (w : World) (oldA oldB a b : Body) : Body × Option Body :=
  let (pa,pb) := solve w oldA oldB a b
  match pb with
  | some mob => if canOccupy w pa && canOccupy w mob && !overlap pa mob then
                  (pa,some mob) else (a,none)
  | none => (a,none)

theorem resolve_clear (w : World) (oldA oldB a b : Body) (clear : canOccupy w a = true) :
    canOccupy w (resolve w oldA oldB a b).1 = true := by
  unfold resolve
  split <;> (try split) <;> simp_all
  split <;> simp_all

theorem resolve_separated (w : World) (oldA oldB a b mob : Body)
    (live : (resolve w oldA oldB a b).2 = some mob) :
    overlap (resolve w oldA oldB a b).1 mob = false ∧ canOccupy w mob = true := by
  unfold resolve at *
  split at * <;> (try split at *) <;> simp_all
  split at * <;> simp_all

end Voxel.Contact
