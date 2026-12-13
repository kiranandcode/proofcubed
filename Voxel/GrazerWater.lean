import Voxel.Physics

namespace Voxel.GrazerWater
open Physics

private def footprint (height : Int) (b : Body) (visit : Pos → Bool) : Bool := Id.run do
  let x0 := (b.x-449)/1000
  let z0 := (b.z-449)/1000
  let y0 := (b.y+401)/1000
  for x in [:((b.x+449)/1000-x0+1).toNat] do
    for y in [:((b.y+height-401)/1000-y0+1).toNat] do
      for z in [:((b.z+449)/1000-z0+1).toNat] do
        if visit ⟨x0+x,y0+y,z0+z⟩ then return true
  return false

def immersed (height : Int) (w : World) (b : Body) : Bool :=
  footprint height b (fun p => (w.get p).isWater)

private structure Current where
  x : Float := 0
  y : Float := 0
  z : Float := 0
  deriving Inhabited

private def normalize (v : Current) : Current :=
  let n := (v.x*v.x + v.y*v.y + v.z*v.z).sqrt
  if n < 0.0001 then {} else ⟨v.x/n,v.y/n,v.z/n⟩

private def depth : Block → Int
  | .water | .flowing _ true => 0
  | .flowing n false => n.val
  | _ => -1

private def flowVector (w : World) (p : Pos) (water : Block) : Current := Id.run do
  let level := depth water
  let falling := match water with | .flowing _ true => true | _ => false
  let mut vx := 0
  let mut vz := 0
  let mut fallsAgainstWall := false
  for (dx,dz) in ([(-1,0),(0,-1),(1,0),(0,1)] : List (Int × Int)) do
    let q := {p with x := p.x+dx,z := p.z+dz}
    let b := w.get q
    if falling && [b,w.get {q with y := q.y+1}].any (fun side => !side.passable && side != .ice) then
      fallsAgainstWall := true
    let next := depth b
    let below := if next < 0 && b.passable then depth (w.get {q with y := q.y-1}) else -1
    let step := if next ≥ 0 then next-level else if below ≥ 0 then below+8-level else 0
    vx := vx+dx*step
    vz := vz+dz*step
  let v := normalize ⟨vx.toInt64.toFloat,0,vz.toInt64.toFloat⟩
  return if fallsAgainstWall then normalize {v with y := -6} else v

def current (height : Int) (w : World) (b : Body) : Int × Int × Int := Id.run do
  let x0 := (b.x-449)/1000
  let y0 := (b.y+401)/1000
  let z0 := (b.z-449)/1000
  let mut total : Current := {}
  for x in [:((b.x+449)/1000-x0+1).toNat] do
    for y in [:((b.y+height-401)/1000-y0+1).toNat] do
      for z in [:((b.z+449)/1000-z0+1).toNat] do
        let p : Pos := ⟨x0+x,y0+y,z0+z⟩
        let block := w.get p
        if block.isWater then
          let part := flowVector w p block
          total := ⟨total.x+part.x,total.y+part.y,total.z+part.z⟩
  let v := normalize total
  let micro := fun (n : Float) => (n*14000).round.toInt64.toInt
  return (micro v.x,micro v.y,micro v.z)

def liquidAtHull (height : Int) (w : World) (b : Body) : Bool := Id.run do
  let lower := fun (n : Int) => n/1000 - (if n < 0 then 1 else 0)
  let x0 := lower (b.x-450)
  let z0 := lower (b.z-450)
  let y0 := lower b.y
  for x in [:((b.x+449)/1000-x0+1).toNat] do
    for z in [:((b.z+449)/1000-z0+1).toNat] do
      for y in [:((b.y+height)/1000-y0+1).toNat] do
        if (w.get ⟨x0+x,y0+y,z0+z⟩).isLiquid then return true
  return false

def damp (v : Int) : Int := (v*4).tdiv 5

def vertical (vy : Int) (paddle : Bool) : Int := vy*50 + (if paddle then 40000 else 0)

def nextVertical (step : Int) (vault : Bool) : Int :=
  if vault then 6000 else ((damp step-20000).tdiv 50)

theorem shore_velocity (step : Int) : nextVertical step true = 6000 := rfl

end Voxel.GrazerWater
