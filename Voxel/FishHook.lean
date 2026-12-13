import Voxel.Arrows

namespace Voxel.Fishing

structure Hook where
  pos : Pos
  velocity : Pos := ⟨0,0,0⟩
  age : Nat := 0
  biteTicks : Nat := 0
  groundTicks : Nat := 0
  embedded : Option (Pos × Block) := none
  attached : Option Arrows.Victim := none
  rng : Nat := 0
  deriving Inhabited, Repr, BEq

def biteStarted (before after : Option Hook) : Bool :=
  after.any (·.biteTicks > 0) && !before.any (·.biteTicks > 0)

def cast (body : Physics.Body) (yaw pitch : Int) (seed : Nat) : Hook :=
  let a := Arrows.launch body yaw pitch seed
  {pos := a.pos, velocity := a.velocity, rng := seed%2^48}

def biteWindow (current chance duration : Nat) (wet : Bool) : Nat :=
  if !wet then current else if current > 0 then current-1
  else if chance == 0 then 10 + duration%30 else 0

theorem new_bite_length (duration : Nat) :
    10 ≤ biteWindow 0 0 duration true ∧ biteWindow 0 0 duration true ≤ 39 := by
  simp [biteWindow]; omega

def reelWear (h : Hook) : Nat :=
  if h.embedded.isSome then 2 else if h.attached.isSome then 3 else if h.biteTicks > 0 then 1 else 0

def returnMotion (fromPos playerPos : Pos) : Pos :=
  let dx := playerPos.x-fromPos.x
  let dy := playerPos.y-fromPos.y
  let dz := playerPos.z-fromPos.z
  let dist := (dx*dx+dy*dy+dz*dz).toInt64.toFloat.sqrt/1000
  ⟨dx*2,dy*2+(1600*dist.sqrt).round.toInt64.toInt,dz*2⟩

def inRange (h : Hook) (b : Physics.Body) : Bool :=
  let (x,y,z) := b.eye
  (h.pos.x-x)^2+(h.pos.y-y)^2+(h.pos.z-z)^2 ≤ (32000 : Int)^2

private def waterTop (w : World) (x y z : Int) : Option Int :=
  let base := 1000*y
  match w.get ⟨x,y,z⟩ with
  | .water | .flowing _ true => some (base+1000)
  | .flowing level false => some (base+1000-125*level.val)
  | _ => none

private def wetSlices (w : World) (p : Pos) : Nat := Id.run do
  let mut count := 0
  for i in [:5] do
    let low := p.y + (i : Int)*50
    let wet := [(p.x-125)/1000,(p.x+125)/1000].any fun x =>
      [(p.z-125)/1000,(p.z+125)/1000].any fun z =>
        [low/1000,(low+50)/1000].any fun y => (waterTop w x y z).any (low ≤ ·)
    if wet then count := count+1
  return count

private def randomStep (n : Nat) := (n*0x5deece66d+11)%2^48

private def boundedDraw (state bound : Nat) : Nat × Nat :=
  let limit := 2^31 - 2^31%bound
  let rejected := (2^31%bound)*2^17
  let rec draw (state : Nat) : Nat → Nat × Nat
    | 0 => (0,state)
    | fuel+1 =>
      let next := randomStep state
      let bits := next/2^17
      if bits < limit then (bits%bound,next) else draw next fuel
  draw state (rejected+1)

def splashPitch (h : Hook) : Float32 :=
  let (_,rolled) := boundedDraw h.rng 500
  let (_,duration) := boundedDraw rolled 30
  let a := randomStep duration
  let b := randomStep a
  let unit := fun n : Nat => ((n/2^24).toFloat/16777216).toFloat32
  1+(unit a-unit b)*0.4

def fly (w : World) (h : Hook) : Hook := Id.run do
  let p := Arrows.plus h.pos h.velocity
  let water := wetSlices w p
  let (chance,rng) := if water > 0 && h.biteTicks == 0 then boundedDraw h.rng 500 else (1,h.rng)
  let first := chance == 0
  let (duration,rng) := if first then boundedDraw rng 30 else (0,rng)
  let bite := biteWindow h.biteTicks chance duration (water > 0)

  let rng := if first then Nat.repeat randomStep 32 rng else rng
  let (dip,rng) := if bite > 0 then
    let a := randomStep rng
    let b := randomStep a
    let c := randomStep b
    (((a/2^24)*(b/2^24)*(c/2^24)*200/2^72 : Nat),c)
    else (0,rng)
  let vertical := h.velocity.y - (if first then 200 else 0) - (dip : Int) + 16*(water : Int)-40
  let drag : Int := if water > 0 then 828 else 920
  let vy := if water > 0 then (vertical*8).tdiv 10 else vertical
  return {h with
    pos := p, age := h.age+1, biteTicks := bite,
    velocity := ⟨(h.velocity.x*drag).tdiv 1000,(vy*drag).tdiv 1000,(h.velocity.z*drag).tdiv 1000⟩,
    rng := rng}

end Voxel.Fishing
