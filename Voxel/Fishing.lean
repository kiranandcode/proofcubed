import Voxel.Ranged
import Voxel.FishItems

namespace Voxel.Fishing

private def actor (s : Session) : Arrows.Victim → Option (Physics.Body × Int)
  | .player => some (Survival.body s,Physics.height)
  | .resident id => (s.residents.find? (·.id == id)).map fun r => (r.mob.body,(DungeonActors.dimensions r.mob.kind).2)
  | .walker => s.creatures.mob.map fun m => (m.body,Physics.height)
  | .skeleton => s.ranged.skeleton.map fun m => (m.body,Physics.height)
  | .spider => s.spider.map fun m => (m.body,Spider.height)
  | .pig => s.pigs.pig.map fun m => (m.body,Pigs.height)
  | .cow => s.cows.animal.map fun m => (m.body,Grazers.cowHeight)
  | .sheep => s.sheep.animal.map fun m => (m.body,Grazers.cowHeight)

private def actorPoint (b : Physics.Body) (height : Int) : Pos :=
  ⟨b.x,b.y+(height*8).tdiv 10,b.z⟩

private def advance (s : Session) (h : Hook) : Option Hook := Id.run do
  let w := s.game.world
  if let some who := h.attached then
    if let some (body,height) := actor s who then
      return some {h with pos := actorPoint body height}
  let h := {h with attached := none}
  if let some (p,b) := h.embedded then
    if w.get p == b then
      if h.groundTicks+1 ≥ 1200 then return none
      return some {h with groundTicks := h.groundTicks+1}
    let v := h.velocity
    let scaled := fun (n : Int) (tag : Nat) => (n*((hash (h.rng,tag)).toNat%200 : Nat)).tdiv 1000
    return some {h with
      embedded := none,groundTicks := 0,age := 0,
      velocity := ⟨scaled v.x 0,scaled v.y 1,scaled v.z 2⟩}
  let shot : Arrows.Arrow := {pos := h.pos,velocity := h.velocity,age := h.age}
  if let some who := Arrows.nearest w shot (Ranged.targets s) then
    if let some (body,height) := actor s who then
      return some {h with attached := some who,pos := actorPoint body height}
  if let some (distance,p) := Arrows.obstacle w shot then
    return some {h with pos := Arrows.impactPoint shot distance,embedded := some (p,w.get p),groundTicks := 0}
  return some (fly w h)

private def nextHook (s : Session) : Option Hook := do
  let h ← s.hook
  guard (s.health > 0 && (Workbench.hotbarStack s).name == rod && inRange h (Survival.body s))
  if s.worldTime%5 == 0 || s.worldTime%5 == 3 then advance s h else some h

def tick (s : Session) : Session :=
  if s.hook.isNone then s else {s with hook := nextHook s}

theorem tick_safe (s : Session) (h : s.WellFormed) : (tick s).WellFormed := by
  unfold tick
  split <;> exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

theorem switched_rod_cancels (s : Session) (off : (Workbench.hotbarStack s).name ≠ rod) :
    (tick s).hook = none := by
  cases eq : s.hook <;> simp [tick,nextHook,eq,off,guard]

private def tug (s : Session) (who : Arrows.Victim) (v : Pos) : Session :=
  let pull := fun (b : Physics.Body) => {b with
    vy := b.vy+v.y,impulseX := b.impulseX+v.x.tdiv 50,impulseZ := b.impulseZ+v.z.tdiv 50}
  match who with
  | .resident id => {s with residents := s.residents.map fun r =>
      if r.id == id then {r with mob := r.mob.setBody (pull r.mob.body)} else r}
  | .player => {s with body := some (pull (Survival.body s))}
  | .walker => {s with creatures := {s.creatures with mob := s.creatures.mob.map fun m => {m with body := pull m.body}}}
  | .skeleton => {s with ranged := {s.ranged with skeleton := s.ranged.skeleton.map fun m => {m with body := pull m.body}}}
  | .spider => {s with spider := s.spider.map fun m => {m with body := pull m.body}}
  | .pig => {s with pigs := {s.pigs with pig := s.pigs.pig.map fun m => {m with body := pull m.body}}}
  | .cow => {s with cows := {s.cows with animal := s.cows.animal.map fun m => {m with body := pull m.body}}}
  | .sheep => {s with sheep := {s.sheep with animal := s.sheep.animal.map fun m => {m with body := pull m.body}}}

def reel (s : Session) (h : Hook) : Session := Id.run do
  let owner := Survival.body s
  let (x,y,z) := owner.eye
  let v := returnMotion h.pos ⟨x,y,z⟩
  let worn := Workbench.wearPick s (reelWear h)
  let released := {worn with hook := none}
  if let some who := h.attached then return tug released who v
  if h.biteTicks > 0 then
    let fish : Drops.Item := {
      name := raw,count := 1,x := h.pos.x,y := h.pos.y,z := h.pos.z,
      vx := v.x,vy := v.y,vz := v.z,delay := 0,throwPhase := some 0}
    return {released with drops := released.drops.push fish,message := "Caught a fish."}
  return released

def use (s : Session) (yaw pitch : Int) : Session :=
  if s.health == 0 || (Workbench.hotbarStack s).name != rod then s else
    match s.hook with
    | some h => reel s h
    | none =>
      let b := Survival.body s
      {s with hook := some (cast b yaw pitch (hash (s.worldTime,b.x,b.y,b.z,yaw,pitch)).toNat),
              message := "Cast the line."}

private theorem wear_keeps_drops (s : Session) (n : Nat) :
    (Workbench.wearPick s n).drops = s.drops := by
  unfold Workbench.wearPick
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem reel_fish (s : Session) (h : Hook) (free : h.attached = none) (bite : 0 < h.biteTicks) :
    (reel s h).hook = none ∧ ∃ fish : Drops.Item, fish.name = raw ∧ fish.count = 1 ∧
    (reel s h).drops = s.drops.push fish := by
  simp [reel,free,bite,wear_keeps_drops]
  exact ⟨_,rfl,rfl,rfl⟩

end Voxel.Fishing
