import Voxel.FirstPerson
import Voxel.SurvivalProofs

namespace Voxel.Boating
open Boats

def aimed (s : Session) (yaw pitch : Int) : Option (Nat × Rat) := Id.run do
  let mut best : Option (Nat × Rat) := none
  let eye := (Survival.body s).eye
  for h : i in [:s.boats.size] do
    let b := s.boats[i]
    if (b.x-eye.1).natAbs > 5000 || (b.z-eye.2.2).natAbs > 5000 then continue
    let some t := Sight.hitBox s.game.world eye yaw pitch 4000
      (b.x-radius,b.y,b.z-radius) (b.x+radius,b.y+height,b.z+radius) | continue
    if best.all (fun pair => t < pair.2) then best := some (i,t)
  return best

def selected (s : Session) : Bool := (Workbench.hotbarStack s).name == item

def launch (s : Session) (p : Pos) (yaw : Int) : Session := Id.run do
  let w := s.game.world
  if s.health == 0 || !selected s || !s.canReach p Sight.liquidReach || (w.get p).passable && w.get p != .water then return s
  let centre : Hull := {x := p.x*1000+500, y := (p.y+1)*1000, z := p.z*1000+500, yaw := yaw%360}
  let player := Survival.body s
  let hull := centre
  let intersects := (player.x-hull.x).natAbs < radius+Physics.radius &&
      (player.z-hull.z).natAbs < radius+Physics.radius && player.y < hull.y+height && hull.y < player.y+Physics.height
  if intersects || !clear w hull || s.boats.any (overlaps hull) || s.carts.any (fun c => cartMeetsBoat s.rails c hull) then
    return {s with message := "The boat needs more room."}
  let (bag,removed) := Workbench.takeSelected s false
  if removed.name != item || removed.count != 1 then return s
  return {bag with boats := s.boats.push hull, message := "Boat launched. Use the hull to board."}

def dismount (s : Session) : Session := Id.run do
  let some i := s.ridingBoat | return s
  let some b := s.boats[i]? | return {s with ridingBoat := none}
  let rider := seat b
  let w := s.game.world
  for (dx,dz) in [(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1)] do
    for dy in [0,500,1000] do
      let top := Physics.sweep w rider .y dy
      if top.y != rider.y+dy then continue
      let side := Physics.sweep w (Physics.sweep w top .x (dx*1150)) .z (dz*1150)
      if side.x != rider.x+dx*1150 || side.z != rider.z+dz*1150 then continue
      if !s.boats.any (fun boat => (side.x-boat.x).natAbs < radius+Physics.radius &&
            (side.z-boat.z).natAbs < radius+Physics.radius && side.y < boat.y+height && boat.y < side.y+Physics.height) then
        return {s with body := some side, ridingBoat := none, message := "Left the boat."}
  return {s with message := "No room to leave the boat."}

def useAim (s : Session) (yaw pitch : Int) : Session := Id.run do
  if s.health == 0 || s.ridingCart.isSome then return s
  if s.ridingBoat.isSome then return dismount s
  if let some (i,_) := aimed s yaw pitch then
    let some b := s.boats[i]? | return s
    if !Physics.canOccupy s.game.world (seat b) then return {s with message := "The seat is blocked."}
    return {s with ridingBoat := some i, body := some (seat b), message := "W/S throttle  A/D steer  Use to leave"}
  if selected s then
    let some p := boatTargetFrom s.game.world (Survival.body s).eye yaw pitch | return {s with message := "Aim at a block or water source."}
    return launch s p yaw
  return s

def wreckage (b : Hull) : Array Drops.Item :=
  #["default:wood","default:wood","default:wood","default:stick","default:stick"].mapIdx fun i name =>
    {name,count := 1,x := b.x,y := b.y+height/2,z := b.z,
     vx := 14*(((i : Int)*2%5)-2),vz := 16*(((i : Int)*3%5)-2),vy := 35,delay := 50}

def punch (s : Session) (i : Nat) : Session := Id.run do
  if s.health == 0 || s.ridingBoat.isSome then return s
  let some b := s.boats[i]? | return s
  if let some damage := VehicleDamage.strike b.damage (Workbench.hotbarStack s).name then
    return {s with boats := s.boats.setIfInBounds i {b with damage},message := "Hull damaged."}
  return {s with boats := s.boats.eraseIdxIfInBounds i,drops := s.drops ++ wreckage b,message := "Boat broke."}

theorem punch_break_drop (s : Session) (i : Nat) (hull : Hull) (alive : s.health ≠ 0)
    (off : s.ridingBoat = none) (target : s.boats[i]? = some hull)
    (fatal : VehicleDamage.strike hull.damage (Workbench.hotbarStack s).name = none) :
    (punch s i).drops = s.drops ++ wreckage hull ∧ (punch s i).boats = s.boats.eraseIdxIfInBounds i := by
  simp [punch,alive,off,target,fatal]

private structure Fleet where
  boats : Array Hull := #[]
  rider : Option Nat := none
  drops : Array Drops.Item

private def fleet (s : Session) (input : Physics.Input) : Fleet := Id.run do
  let mut result : Fleet := {drops := s.drops}
  for h : i in [:s.boats.size] do
    let free := fun candidate => !s.carts.any (fun c => cartMeetsBoat s.rails c candidate) &&
      !result.boats.any (overlaps candidate) && !(s.boats.zipIdx.any fun (other,j) => j > i && overlaps other candidate)
    let occupied := s.ridingBoat == some i
    let (boat,crashed) := Boats.motion s.game.world s.boats[i] input occupied free
    if crashed then
      result := {result with drops := result.drops ++ wreckage boat}
    else
      let idx := result.boats.size
      result := {result with boats := result.boats.push {boat with damage := VehicleDamage.recover boat.damage s.worldTime},
                             rider := if occupied then some idx else result.rider}
  return result

def advance (s : Session) (input : Physics.Input) : Session :=
  let next := fleet s input
  {s with boats := next.boats,ridingBoat := next.rider,drops := next.drops}

theorem advance_safe (s : Session) (input : Physics.Input) (ok : s.WellFormed) :
    (advance s input).WellFormed := ⟨ok.addressed,ok.standing,ok.slotValid,ok.aimMin,ok.aimMax⟩

end Voxel.Boating
