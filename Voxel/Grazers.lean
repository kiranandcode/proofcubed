import Voxel.Contact
import Voxel.Sight
import Voxel.GrazerWander
import Voxel.GrazerGaze
import Voxel.GrazerWater
import Voxel.LivingImpact

namespace Voxel.Grazers
open Lean Physics

private local instance {n : Nat} : ToJson (Fin n) := ⟨fun x => toJson x.val⟩
private local instance {n : Nat} : FromJson (Fin n) where
  fromJson? j := do
    let k : Nat ← fromJson? j
    if h : k < n then return ⟨k,h⟩ else throw "Grazing animal value exceeds range"

structure Animal where
  body : Body
  yaw : Int := 0
  health : Fin 11 := 10
  hurt : Nat := 0

  flee : Nat := 0
  stride : Nat := 0
  yieldCount : Fin 3 := 1
  wander : Option GrazerWander.Brain := none
  impact : Option LivingImpact.Window := none

  gaze : Option GrazerGaze.Pose := none
  deriving Repr, BEq, Inhabited, ToJson, FromJson

structure State where
  animal : Option Animal := none
  waitTicks : Nat := 60
  serial : Nat := 0
  deriving Repr, BEq, Inhabited, ToJson, FromJson

def Animal.renderPose (p : Animal) : Int × (Float × Float) :=
  match p.gaze with
  | none => (p.yaw,(0,0))
  | some g =>
    let body := GrazerGaze.renderBodyDegrees g.body
    let look := (p.wander.map (·.yawMilli)).getD (p.yaw*1000)
    let relativeMilli := (look - body*1000 + 180000) % 360000 - 180000
    let rel := (relativeMilli.toInt64.toFloat/1000).toFloat32
    (body,(rel.toFloat*0.017453292519943295,g.pitch.toFloat*0.017453292519943295))

def radius : Int := 450
def cowHeight : Int := 1300

def randomWord (n : Nat) := (1664525*n+1013904223)%4294967296

def clear (height : Int) (w : World) (b : Body) : Bool :=
  clearVolume w (b.x-radius) (b.x+radius) b.y (b.y+height) (b.z-radius) (b.z+radius)

def overlapsCell (height : Int) (b : Body) (p : Pos) : Bool :=
  b.x-radius < 1000*(p.x+1) && 1000*p.x < b.x+radius &&
  b.y < 1000*(p.y+1) && 1000*p.y < b.y+height &&
  b.z-radius < 1000*(p.z+1) && 1000*p.z < b.z+radius

def touches (height : Int) (player pig : Body) : Bool :=
  (player.x-pig.x).natAbs < (Physics.radius+radius).toNat &&
  (player.z-pig.z).natAbs < (Physics.radius+radius).toNat &&
  player.y < pig.y+height && pig.y < player.y+Physics.height

def hit (height : Int) (w : World) (eye : Sight.Point) (yaw pitch : Int) (pig : Animal) : Option Rat :=
  let b := pig.body
  Sight.hitBox w eye yaw pitch 3000 (b.x-radius,b.y,b.z-radius) (b.x+radius,b.y+height,b.z+radius)

private def clip (height : Int) (w : World) (b target boundary : Body) : Body :=
  if clear height w target then target else if clear height w boundary then boundary else b

private theorem clip_clear (height : Int) (w : World) (b target boundary : Body) (valid : clear height w b = true) :
    clear height w (clip height w b target boundary) = true := by unfold clip; split <;> first | assumption | split <;> assumption

def slide (height : Int) (w : World) (b : Body) (axis : Axis) (delta : Int) : Body :=
  let d := max (-750) (min 750 delta)
  let move := fun (v : Int) => match axis with
    | .x => {b with x := b.x+v} | .y => {b with y := b.y+v} | .z => {b with z := b.z+v}
  let (lo,hi) := match axis with
    | .x => (b.x-radius,b.x+radius) | .y => (b.y,b.y+height) | .z => (b.z-radius,b.z+radius)
  let target := move d
  let clipped := move (if d > 0 then (-hi)%1000 else -(lo%1000))
  clip height w b target clipped

theorem slide_clear (height : Int) (w : World) (b : Body) (a : Axis) (d : Int) (h : clear height w b = true) :
    clear height w (slide height w b a d) = true := by
  apply clip_clear; exact h

private structure Drive where
  yaw : Int
  dx : Int := 0
  dz : Int := 0
  jump : Bool := false
  walking : Bool := false
  brain : Option GrazerWander.Brain := none
  wet : Bool := false
  stepWater : Bool := false
  currentY : Int := 0
  impactTravel : Bool := false
  edge : Bool := false
  pose : Option GrazerGaze.Pose := none

private def drive (height : Int) (w : World) (time serial : Nat) (player : Body) (p : Animal)
    (light : Pos → Nat) : Drive := Id.run do
  let b := p.body
  let wet := GrazerWater.immersed height w b
  let impactTravel := p.impact.any (·.ticks > 0)
  if time%5 != 0 && time%5 != 3 then
    return {yaw := p.yaw,walking := p.wander.any (!·.path.isEmpty),brain := p.wander,wet,impactTravel}
  let initial := p.wander.getD {seed := JavaRandom.seed (time + 7919*serial + b.x.natAbs + 31*b.z.natAbs),
                                 yawMilli := p.yaw*1000}
  let start : Pos := ⟨(b.x-radius)/1000,b.y/1000,(b.z-radius)/1000⟩
  let columns := fun x z => (w.column x z).sample
  let score := fun q => GrazerWander.weight w.get (fun pos =>
    if (w.get pos).passable then light pos else 0) q
  let action := GrazerWander.decide (GrazerWander.route columns (height ≥ 1000) start) score
    b.x b.y b.z ⟨player.x,player.y+Physics.eyeHeight,player.z⟩ (wet || (w.get b.cell).isLava) initial
  let grounded := if impactTravel then b.grounded else !clear height w {b with y := b.y-1}
  let (cx,cy,cz) := if wet then GrazerWater.current height w b else (0,0,0)
  let (walkX,walkZ) := GrazerWander.motion (grounded && !wet) action
  let vx := walkX+cx
  let vz := walkZ+cz
  let damping : Int := if wet then 800 else if grounded then 546 else 910
  let brain := {action.brain with vx := (vx*damping).tdiv 1000,vz := (vz*damping).tdiv 1000}
  let kind := if height ≥ 1000 then GrazerGaze.Kind.sheep else .pig
  let look := (brain.yawMilli.toInt64.toFloat/1000).toFloat32
  let prior := p.gaze.getD (GrazerGaze.start (p.yaw.toInt64.toFloat.toFloat32) b.x b.z)
  let pose := GrazerGaze.step kind prior action.faced look b.x b.y b.z player.x (player.y+Physics.eyeHeight) player.z
  return ⟨(brain.yawMilli+500)/1000,vx.tdiv 1000,vz.tdiv 1000,action.jump,action.walk,some brain,wet,wet,cy,impactTravel,true,some pose⟩

private def waterDrive (height : Int) (w : World) (b : Body) (d : Drive) : Body := Id.run do
  let dy := GrazerWater.vertical b.vy d.jump + d.currentY
  let y := slide height w b .y (dy.tdiv 1000)
  let dx := d.dx+b.impulseX
  let dz := d.dz+b.impulseZ
  let x := slide height w y .x dx
  let next := slide height w x .z dz
  let hitX := next.x != b.x+dx
  let hitZ := next.z != b.z+dz
  let afterY := if y.y == b.y+dy.tdiv 1000 then dy else 0
  let residual := GrazerWater.nextVertical afterY false
  let probe := {next with
    x := next.x + (if hitX then 0 else GrazerWater.damp dx)
    z := next.z + (if hitZ then 0 else GrazerWater.damp dz)
    y := b.y+600+residual.tdiv 20}
  let vault := (hitX || hitZ) && clear height w probe && !GrazerWater.liquidAtHull height w probe
  return {next with
    vy := GrazerWater.nextVertical afterY vault,
    grounded := !clear height w {next with y := next.y-1},
    impulseX := GrazerWater.damp b.impulseX,impulseZ := GrazerWater.damp b.impulseZ}

private def impactTravel (height : Int) (w : World) (b : Body) (d : Drive) : Body :=
  let vy := if d.jump && b.grounded then 8400 else b.vy
  let dy := vy.tdiv 20
  let y := slide height w b .y dy
  let x := slide height w y .x d.dx
  let foot := slide height w x .z d.dz
  let hitY := y.y != b.y+dy
  {foot with vy := (((if hitY then 0 else vy)-1600)*98).tdiv 100, grounded := hitY && dy < 0}

private def applyDrive (height : Int) (w : World) (b : Body) (d : Drive) : Body :=
  if d.wet then (if d.stepWater then waterDrive height w b d else b) else
  if d.impactTravel then (if d.edge then impactTravel height w b d else b) else
  let x := slide height w b .x (d.dx+b.impulseX)
  let z := slide height w x .z (d.dz+b.impulseZ)
  let ground := !clear height w {z with y := z.y-1}
  let wall := d.walking && (x.x != b.x+d.dx+b.impulseX || z.z != b.z+d.dz+b.impulseZ)
  let speed := if ground && (wall || d.jump) then 5600 else max (-24000) (b.vy-420)
  let next := slide height w z .y (speed/50)
  {next with vy := if next.y != z.y+speed/50 then 0 else speed,
                         grounded := !clear height w {next with y := next.y-1},
                         impulseX := b.impulseX.tdiv 5*4,impulseZ := b.impulseZ.tdiv 5*4}

def advance (height : Int) (w : World) (time serial : Nat) (player : Body) (p : Animal)
    (light : Pos → Nat := fun _ => 15) : Animal :=
  let d := drive height w time serial player p light
  let foot := applyDrive height w p.body d
  let moved := d.edge || (!d.wet && !d.impactTravel)
  let hitX := moved && foot.x != p.body.x+d.dx+p.body.impulseX
  let hitZ := moved && foot.z != p.body.z+d.dz+p.body.impulseZ
  let brain := if hitX || hitZ then d.brain.map (fun s =>
    {s with vx := if hitX then 0 else s.vx,vz := if hitZ then 0 else s.vz}) else d.brain
  let impact := p.impact.map (LivingImpact.advance time)
  let hurt := impact.elim (p.hurt-1) (fun w => ((w.ticks-10)*5+1)/2)
  {p with body := foot,yaw := d.yaw,wander := brain,impact,hurt,flee := 0,gaze := d.pose <|> p.gaze,
          stride := if d.walking then (p.stride+1)%48 else 0}

private theorem applyDrive_clear (height : Int) (w : World) (b : Body) (d : Drive)
    (h : clear height w b = true) : clear height w (applyDrive height w b d) = true := by
  let x := slide height w b .x (d.dx+b.impulseX)
  let z := slide height w x .z (d.dz+b.impulseZ)
  have hx : clear height w x = true := slide_clear _ _ _ _ _ h
  have hz : clear height w z = true := slide_clear _ _ _ _ _ hx
  have vertical (delta : Int) := slide_clear height w z .y delta hz
  unfold applyDrive
  split
  · split
    · let y := slide height w b .y ((GrazerWater.vertical b.vy d.jump + d.currentY).tdiv 1000)
      let u := slide height w y .x (d.dx+b.impulseX)
      have hy : clear height w y = true := slide_clear _ _ _ _ _ h
      have hu : clear height w u = true := slide_clear _ _ _ _ _ hy
      exact slide_clear height w u .z (d.dz+b.impulseZ) hu
    · exact h
  · split
    · split
      · let v := if d.jump && b.grounded then 8400 else b.vy
        let y := slide height w b .y (v.tdiv 20)
        have hy : clear height w y = true := slide_clear _ _ _ _ _ h
        have hx : clear height w (slide height w y .x d.dx) = true := slide_clear _ _ _ _ _ hy
        exact slide_clear height w _ .z d.dz hx
      · exact h
    · exact vertical _

theorem advance_clear (height : Int) (w : World) (t serial : Nat) (player : Body) (p : Animal)
    (light : Pos → Nat) (h : clear height w p.body = true) :
    clear height w (advance height w t serial player p light).body = true := by
  exact applyDrive_clear height w p.body (drive height w t serial player p light) h

theorem advance_hurt_legacy (height : Int) (w : World) (time serial : Nat) (player : Body) (p : Animal)
    (legacy : p.impact = none) : (advance height w time serial player p).hurt = p.hurt-1 := by
  simp only [advance,legacy,Option.map_none,Option.elim_none]

private def separate (height : Int) (w : World) (oldPlayer player oldPig pig : Body) : Body × Option Body := Id.run do
  if !touches height player pig then return (player,some pig)
  let ax : Bool := (player.x-pig.x).natAbs ≥ (player.z-pig.z).natAbs
  for x in [ax,!ax] do
    let coord := fun (b : Body) => if x then b.x else b.z
    let axis := if x then Axis.x else Axis.z
    let side := if coord player < coord pig then 1 else -1
    let gap := 750-(coord player-coord pig).natAbs
    let moved := slide height w pig axis (side*gap)
    let rest := max 0 (750-(coord player-coord moved).natAbs : Int)
    let pa := Physics.sweep w player axis (-side*rest)
    if !touches height pa moved then return (pa,some moved)
  if !touches height oldPlayer oldPig && canOccupy w oldPlayer && clear height w oldPig then return (oldPlayer,some oldPig)
  return (player,none)

def encounter (height : Int) (spawn : World → Nat → Body → Nat → Option Animal) (w : World) (time : Nat) (oldPlayer player : Body) (s : State) (light : Pos → Nat := fun _ => 15) : Body × State :=
  let reset := {s with animal := none,waitTicks := 250}
  match s.animal with
  | none =>
    if s.waitTicks > 0 then (player,{s with waitTicks := s.waitTicks-1})
    else (player,{animal := spawn w time player s.serial,serial := s.serial+1,waitTicks := 100})
  | some p =>
    if !clear height w p.body || (p.body.x-player.x).natAbs > 48000 || (p.body.z-player.z).natAbs > 48000 then (player,reset)
    else
      let next := advance height w time s.serial player p light
      let (pa,pb) := separate height w oldPlayer player p.body next.body
      match pb with
      | some b => if canOccupy w pa && clear height w b && !touches height pa b then
                    (pa,{s with animal := some {next with body := b}}) else (player,reset)
      | none => (player,reset)

theorem encounter_player_clear (height : Int) (spawn : World → Nat → Body → Nat → Option Animal) (w : World) (t : Nat) (old pa : Body) (s : State) (valid : canOccupy w pa = true) (light : Pos → Nat := fun _ => 15) :
    canOccupy w (encounter height spawn w t old pa s light).1 = true := by
  unfold encounter
  dsimp only
  split
  · split <;> exact valid
  · split
    · exact valid
    · split
      · split
        · rename_i good
          simp only [Bool.and_eq_true] at good
          exact good.1.1
        · exact valid
      · exact valid

structure Strike where
  state : State
  landed : Bool := false
  yield : Nat := 0
  deriving Inhabited

def injure (p : Animal) (damage : Nat) : Animal :=
  let afterSound := fun (b : GrazerWander.Brain) =>
    {b with seed := (JavaRandom.bits 24 ((JavaRandom.bits 24 b.seed).2)).2}
  {p with health := ⟨p.health.val-damage,by have := p.health.isLt; omega⟩,
          hurt := 25, impact := some ⟨20,damage⟩, flee := 0, wander := p.wander.map afterSound}

theorem injury_keeps_path (p : Animal) (damage : Nat) :
    (injure p damage).wander.map (·.path) = p.wander.map (·.path) := by
  simp [injure, Option.map_map, Function.comp_def]

private def knock (p : Animal) (fromPos : Option Body) (fallbackYaw : Int) : Animal := Id.run do
  let some a := fromPos | return p
  let b := p.body
  let brain := p.wander.getD {seed := JavaRandom.seed (b.x.natAbs+31*b.z.natAbs),yawMilli := p.yaw*1000}
  let (fx,fz) := Physics.horizontal {forward := 1, yaw := fallbackYaw}
  let (dx,dz) := LivingImpact.horizontal (b.x-a.x) (b.z-a.z) fx fz
  let vx := (brain.vx+b.impulseX*1000).tdiv 2+dx
  let vz := (brain.vz+b.impulseZ*1000).tdiv 2+dz
  return {p with
    wander := some {brain with vx,vz}, body := {b with vy := LivingImpact.vertical b.vy,impulseX := 0,impulseZ := 0}}

private def finishImpact (s : State) (p : Animal) : Option Animal → Strike
  | none => ⟨s,false,0⟩
  | some worn => if worn.health.val == 0 then ⟨{s with animal := none,waitTicks := 500},true,p.yieldCount.val⟩
    else ⟨{s with animal := some worn},true,0⟩

def damageAt (s : State) (damage : Nat) (source : Option Body) (fallbackYaw : Int := 0) : Strike :=
  match s.animal with
  | none => ⟨s,false,0⟩
  | some p =>
    let result : Option Animal := match LivingImpact.response p.impact p.hurt damage with
      | .blocked => none
      | .full => some (injure (knock p source fallbackYaw) damage)
      | .extra n => some {p with
          health := ⟨p.health.val-n,by have := p.health.isLt; omega⟩,
          impact := p.impact.map (fun w => {w with lastDamage := damage})}
    finishImpact s p result

def punch (height : Int) (w : World) (a : Body) (yaw pitch : Int) (damage : Nat) (s : State) : Strike :=
  if s.animal.any (fun p => (hit height w a.eye yaw pitch p).isSome) then damageAt s damage (some a) yaw
  else ⟨s,false,0⟩

theorem damage_blocked (s : State) (p : Animal) (a : Option Body) (d : Nat) (yaw : Int)
    (found : s.animal = some p) (guarded : LivingImpact.response p.impact p.hurt d = .blocked) :
    (damageAt s d a yaw).state = s ∧ (damageAt s d a yaw).landed = false := by
  simp [damageAt,found,guarded,finishImpact]

theorem partial_preserves_motion (s : State) (p : Animal) (a : Option Body) (d n : Nat) (yaw : Int)
    (found : s.animal = some p) (extra : LivingImpact.response p.impact p.hurt d = .extra n)
    (survives : n < p.health.val) :
    ((damageAt s d a yaw).state.animal.map (·.body)) = some p.body ∧
    ((damageAt s d a yaw).state.animal.map (·.wander)) = some p.wander := by
  have h : p.health.val-n ≠ 0 := by omega
  simp [damageAt,found,extra,finishImpact,h]

theorem punch_yield (height : Int) (w : World) (a : Body) (yaw pitch : Int) (d : Nat) (s : State) :
    (punch height w a yaw pitch d s).yield ≤ 2 ∧
    ((punch height w a yaw pitch d s).yield > 0 → (punch height w a yaw pitch d s).state.animal = none) := by
  unfold punch
  split
  · unfold damageAt
    split
    · simp
    · rename_i p _

      have bound (candidate : Option Animal) :
          (finishImpact s p candidate).yield ≤ 2 ∧
          ((finishImpact s p candidate).yield > 0 → (finishImpact s p candidate).state.animal = none) := by
        cases candidate with
        | none => simp [finishImpact]
        | some q =>
          simp only [finishImpact]
          split
          · exact ⟨by have := p.yieldCount.isLt; dsimp only; omega,fun _ => rfl⟩
          · simp
      exact bound _
  · simp

end Voxel.Grazers
