import Voxel.FirstPerson
import Voxel.TallGrass

namespace Voxel.Placement

abbrev Box := Sight.Point × Sight.Point

private def scaled (p : Sight.Point) : Sight.Point := (4*p.1,4*p.2.1,4*p.2.2)

private def bounds (p : Pos) (inset height : Int) : Box :=
  let x := 4000*p.x
  let y := 4000*p.y
  let z := 4000*p.z
  ((x+inset,y,z+inset),(x+4000-inset,y+height,z+4000-inset))

def fixtureBox (s : Session) (p : Pos) : Option Box := do
  let soil := {p with y := p.y-1}
  if let some torch := s.torches.find? (·.cell == p) then
    let (lo,hi) := torch.pickBox
    return (scaled lo,scaled hi)
  if s.rails.has p then return bounds p 0 (if (Rails.gradeUp s.rails p).isSome then 2500 else 500)
  if let some part := s.circuit.at? soil then return match part with
    | .wire => bounds p 0 250
    | .plate _ pressed => bounds p 250 (if pressed.isSome then 125 else 250)
    | .lever _ => bounds p 1000 2400
    | .lamp => bounds p 720 2240
  if s.crops.any (·.1 == soil) then return bounds p 0 1000
  if s.hasSapling soil || TallGrass.present s soil then return bounds p 400 3200
  none

private def intersect (eye delta : Sight.Point) (box : Box) : Option (Rat × Pos) := Id.run do
  let (lo,hi) := box
  let (x,y,z) := eye
  let (u,v,w) := delta
  let mut first : Option (Rat × Pos) := none
  for (distance,velocity,normal) in [
      (lo.1-x,u,Pos.mk (-1) 0 0),(hi.1-x,u,Pos.mk 1 0 0),
      (lo.2.1-y,v,Pos.mk 0 (-1) 0),(hi.2.1-y,v,Pos.mk 0 1 0),
      (lo.2.2-z,w,Pos.mk 0 0 (-1)),(hi.2.2-z,w,Pos.mk 0 0 1)] do
    if velocity == 0 then continue
    let t : Rat := (distance : Rat)/(velocity : Rat)
    if t < 0 || t ≥ 1 || first.any (fun hit => hit.1 ≤ t) then continue
    let within := fun (origin step low high : Int) =>
      let point := origin*t.den+step*t.num
      low*t.den ≤ point && point ≤ high*t.den
    if within x u lo.1 hi.1 && within y v lo.2.1 hi.2.1 && within z w lo.2.2 hi.2.2 then
      first := some (t,normal)
  return first

def surface (s : Session) (yaw pitch : Int) : Option (Pos × Pos) := Id.run do
  let eye := (s.body.getD (Physics.spawn s.player)).eye
  let (x,y,z) := eye
  let delta := Sight.rayDelta yaw pitch Sight.blockReachMm
  let (dx,dy,dz) := delta
  let endpoint := (x+dx,y+dy,z+dz)
  let base : Pos := ⟨(min x (x+dx))/1000,(min y (y+dy))/1000,(min z (z+dz))/1000⟩
  let mut best : Option (Rat × Pos × Pos) := none
  for ix in [:(max x (x+dx)/1000-base.x+1).toNat] do
    for iy in [:(max y (y+dy)/1000-base.y+1).toNat] do
      for iz in [:(max z (z+dz)/1000-base.z+1).toNat] do
        let p : Pos := ⟨base.x+ix,base.y+iy,base.z+iz⟩
        let some box := fixtureBox s p | continue
        let some (t,d) := intersect (scaled eye) (scaled delta) box | continue
        if best.all (fun h => t < h.1) && Sight.clear s.game.world eye endpoint t then
          best := some (t,p,⟨p.x+d.x,p.y+d.y,p.z+d.z⟩)
  return (best.map Prod.snd).orElse fun _ => crosshairFrom s.game.world eye yaw pitch

end Voxel.Placement
