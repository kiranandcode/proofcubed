import Voxel.Session
import Voxel.Geometry
import Voxel.FarmRules

namespace Voxel.TallGrass

private def possible (s : Session) (p : Pos) : Bool :=
  p.y == s.game.world.surfaceHeight p.x p.z && (hash (p.x,p.z, (31 : Nat))).toNat%8 == 0 &&
  s.game.world.get p == .grass && s.game.world.get {p with y := p.y+1} == .air &&
  !s.hasTorch {p with y := p.y+1} && !s.rails.has {p with y := p.y+1} && (s.circuit.at? p).isNone

def present (s : Session) (p : Pos) := possible s p && !s.clearedGrass.contains p

def recover (s : Session) (p : Pos) : Session :=
  if s.health == 0 || !s.inReach p || !present s p then s else
  let seed := FarmRules.roll p s.farmTime 30 8 == 0
  {s.notifyRailNeighbors {p with y := p.y+1} with
    clearedGrass := s.clearedGrass.push p
    groundRevision := s.groundRevision+1
    drops := if seed then Drops.spawn s.drops {p with y := p.y+1} "farming:seed_wheat" else s.drops
    message := if seed then "Found wheat seeds." else ""}

def aimed (s : Session) (yaw pitch : Int) : Option (Pos × Bool) := Id.run do
  let eye := (s.body.getD (Physics.spawn s.player)).eye
  let x := eye.1/1000; let z := eye.2.2/1000
  let mut best : Option (Pos × Bool × Rat) := none
  let check := fun (p : Pos) (wild : Bool) (old : Option (Pos × Bool × Rat)) => Id.run do
    let inset : Int := if wild then 100 else 0
    let height : Int := if wild then 800 else 250
    let y := (p.y+1)*1000
    let some t := Sight.hitBox s.game.world eye yaw pitch Sight.blockReachMm (1000*p.x+inset,y,1000*p.z+inset)
      (1000*(p.x+1)-inset,y+height,1000*(p.z+1)-inset) | return old
    if old.any (fun q => q.2.2 ≤ t) then return old
    return some (p,wild,t)
  for (p,_) in s.crops do
    if (x-p.x).natAbs ≤ 5 && (z-p.z).natAbs ≤ 5 then best := check p false best
  for iz in [:11] do
    for ix in [:11] do
      let wx := x+ix-5; let wz := z+iz-5
      let p := Pos.mk wx (s.game.world.surfaceHeight wx wz) wz
      if present s p then best := check p true best
  return best.map (fun q => (q.1,q.2.1))

def mesh (s : Session) (anchor : Pos) : ByteArray := Id.run do
  let cleared : Std.HashSet (Int × Int × Int) := s.clearedGrass.foldl (fun a p => a.insert (p.x,p.y,p.z)) ∅
  let mut out := ByteArray.empty
  for iz in [:72] do
    for ix in [:72] do
      let x := anchor.x+ix-28; let z := anchor.z+iz-28
      let y := s.game.world.surfaceHeight x z
      if y < anchor.y-13 || y ≥ anchor.y+19 || cleared.contains (x,y,z) || !possible s ⟨x,y,z⟩ then continue
      let px := ix.toFloat-28; let pz := iz.toFloat-28; let py := (y+1-anchor.y).toInt64.toFloat
      let uv := Geometry.region 192 208 16 16
      out := Geometry.quad out ⟨px+0.05,py+1,pz+0.05⟩ ⟨px+0.95,py+1,pz+0.95⟩
        ⟨px+0.95,py,pz+0.95⟩ ⟨px+0.05,py,pz+0.05⟩ uv
      out := Geometry.quad out ⟨px+0.95,py+1,pz+0.05⟩ ⟨px+0.05,py+1,pz+0.95⟩
        ⟨px+0.05,py,pz+0.95⟩ ⟨px+0.95,py,pz+0.05⟩ uv
  return out

end Voxel.TallGrass
