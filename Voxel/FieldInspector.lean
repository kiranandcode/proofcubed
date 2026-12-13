import Voxel.FieldNotes
import Voxel.FieldNotebook

namespace Voxel.Native.FieldInspector
open FieldNotebook

private def blockCaption : Block → String
  | .flowing level falling => (if falling then "Falling water " else "Flowing water ") ++ toString level.val
  | .lavaFlow level falling => (if falling then "Falling lava " else "Flowing lava ") ++ toString level.val
  | b => blockName b

private def creatureName : DeathPose.Kind → String
  | .spider => "Spider" | .skeleton => "Skeleton" | .walker => "Walker" | .pig => "Pig" | .cow => "Cow" | .sheep => "Sheep"

private def deathStage (elapsed : Nat) : DeathPose.Kind × Nat :=
  let period := 1600
  (FieldDomains.creatures[(elapsed/period)%FieldDomains.creatures.length]!,
   min DeathPose.lifetime ((elapsed%period)/Physics.tickMillis))

private def flightTick (elapsed : Nat) := min (flightTrace.size-1) ((elapsed%2200)/50)

private def cookingTrace : Array Furnaces.State :=
  let start : Furnaces.State := {
    input := Crafting.Stack.of Fishing.raw 1
    fuel := Crafting.Stack.of "default:coal_lump" 1}
  #[0,125,250,375,499,500].map fun (steps : Nat) => steps.repeat Furnaces.tick start

private def fishExample (elapsed : Nat) : Subject × String :=
  let state := cookingTrace[(elapsed/480)%cookingTrace.size]!
  let done := state.output.name == Fishing.cooked
  let ticks := if done then Furnaces.cookTime else state.cook
  (.fishMeal ticks done, if done then "Cooked fish" else s!"Raw fish  {ticks} / {Furnaces.cookTime}")

private def clickExamples : Array (Subject × String) := Id.run do
  let sticks := Crafting.Stack.of "default:stick" 5
  let start := Workbench.replaceSlots {} (Slots.blank.set! 0 sticks) {}
  let clicks : List Workbench.CellClick := [⟨0,true⟩,⟨36,true⟩,⟨36,true⟩,⟨0,false⟩]
  return (List.range (clicks.length+1)).toArray.map fun n =>
    let w := (Workbench.replayClicks start (clicks.take n)).crafting
    let pack := w.slots[0]!.count
    let cursor := w.held.count
    let grid := w.cells[0]!.count
    (.clickStacks pack cursor grid,s!"Pack {pack}   Cursor {cursor}   Grid {grid}")

private def spawnerExamples : Array (Subject × String) :=
  (Array.range 8).map fun nearby =>
    let result := (Spawner.tick ⟨0,0,0⟩ ⟨500,500,500⟩ 0 nearby (fun _ _ _ => true) (JavaRandom.seed 73)).1
    (.spawnerBatch result.births.length,s!"{nearby} nearby, {result.births.length} born")

private def lapisExamples : Array (Subject × String) := Id.run do
  let p : Pos := ⟨0,21,0⟩
  let ore : Pos := ⟨1,21,0⟩
  let w := ((World.empty.set ⟨0,20,0⟩ .stone).set ⟨1,20,0⟩ .stone).set ore .lapisOre
  let s : Session := {player := p,game := {Game.initial with world := w}}
  let mut samples := #[]
  for (material,label) in [("wood","Wood"),("stone","Stone"),("gold","Gold"),("steel","Iron"),("diamond","Diamond")] do
    let pick := Crafting.Stack.of ("default:pick_" ++ material) 1
    let equipped := Workbench.replaceSlots s (Slots.blank.set! 0 pick) {}
    let count := Drops.quantityOf (Survival.dig equipped ore).drops "overworld:lapis_lazuli" 0
    samples := samples.push (.block .lapisOre,s!"{label} pickaxe")
    samples := samples.push (.harvest "overworld:lapis_lazuli" count,s!"{label} pickaxe: {count} lapis")
  return samples

private def grazingExamples : Array (Subject × String × String) := Id.run do
  let origin : Pos := ⟨0,70,0⟩
  let read := fun (p : Pos) => if p.y == 69 then Block.grass else if p.y < 69 then .dirt else .air
  let light := fun (p : Pos) => (p.x+8).toNat
  let score := GrazerWander.weight read light
  let seed := JavaRandom.seed 73
  let (first,rest) := (GrazerWander.candidates origin seed).1
  let sample := (first :: rest).toArray
  let winner := (GrazerWander.chooseTarget origin score seed).1
  return sample.mapIdx fun i p =>
    (.grazing sample p winner, s!"Spot {i+1}: score {score p} ≤ {score winner}", s!"({p.x}, {p.y}, {p.z})")

private def detectorFrames : Array (Subject × String) := Id.run do
  let p : Pos := ⟨0,0,0⟩
  let mut state : DetectorRail.Update := ⟨RailLogic.placeDetector {} p .east,{},#[]⟩
  let mut frames := #[]
  for tick in [:53] do
    let first : Int := 150*(tick : Int)-1500
    let second := first-1700
    let cart := fun (x : Int) => ({x := x.toInt64.toFloat/1000,y := 0.35,z := 0.5,vx := 0.15,vz := 0} : Rails.CartKinematics)
    let boxes := #[cart first,cart second]
    let count := (boxes.filter (DetectorRail.occupied p)).size
    state := DetectorRail.scheduled state tick boxes
    for box in boxes do state := DetectorRail.moved state box tick boxes
    let lit := state.rails.detectorActive p
    let power := if lit then "ON" else "OFF"
    frames := frames.push (.detector first second count lit,s!"Tick {tick}   Carts {count}   {power}")
  return frames

def illustration (topic : FieldNotes.Topic) (elapsed : Nat) : Option (Subject × String) := do
  match topic with
  | .detector => return detectorFrames[(elapsed/160)%detectorFrames.size]!
  | .grazing =>
    let (subject,caption,_) := grazingExamples[(elapsed/800)%grazingExamples.size]!
    return (subject,caption)
  | .lapis => return lapisExamples[(elapsed/900)%lapisExamples.size]!
  | .spawner => return spawnerExamples[(elapsed/900)%spawnerExamples.size]!
  | .cellClicks => return clickExamples[(elapsed/720)%clickExamples.size]!
  | .fishing =>
    let t := min (catchTrace.size-1) ((elapsed%1700)/22)
    return (.caughtFish t,s!"Catch flight  {t}")
  | .cookingFish => return fishExample elapsed
  | .creatures =>
    let (kind,age) := deathStage elapsed
    let stage := if age ≥ DeathPose.lifetime then "gone" else if age ≥ DeathPose.bodyTicks then "particles" else "falling"
    return (.death kind age,s!"{creatureName kind}: {stage} ({age})")
  | .throwing =>
    let t := flightTick elapsed
    return (.flight t,s!"Throw: step {t}")
  | .blocks =>
    let items : Array Block := #[.stone,.wood,.water,.leaves]
    let b := items[(elapsed/1000)%items.size]!
    return (.block b,blockCaption b)
  | .boat => return (.boat,"Boat hull")
  | .cart | .rail => return (.cart,"Minecart on rail")
  | .pig => return (.pig,"Pig")
  | .ranged => return (.skeleton,"Skeleton archer")
  | .cow => return (.cow,"Cow")
  | .walker => return (.walker,"Walker")
  | .leaves => return (.block .leaves,"Oak leaves")
  | .glowstone =>
    let cycle := elapsed/2600
    let count := Survival.minedCount ⟨0,48,0⟩ .glowstone cycle
    if elapsed%2600 < 1000 then return (.block .glowstone,"Glowstone")
    return (.harvest "overworld:glowstone_dust" count,s!"Pickaxe harvest: {count} dust")
  | .grass => return (.block .grass,"Grass")
  | _ => none

def inspect (span : TheoremText.Span) (session : Session) (elapsed : Nat) (topic : Option FieldNotes.Topic := none) : Inspector := Id.run do
  let base : Inspector := {binder := span.binderName, domain := span.typeText, value := "", count := 0}
  let frame := elapsed/750
  match span.domain with
  | .cellClicks =>
    let i := (elapsed/720)%clickExamples.size
    let (subject,value) := clickExamples[i]!
    return {base with subject,value,index := i,count := clickExamples.size}
  | .block =>
    let cases := FieldDomains.blocks
    let i := frame % cases.length
    let b := cases[i]!
    return {base with subject := .block b, value := blockCaption b, index := i, count := cases.length, exhaustive := true}
  | .entityKind =>
    let (k,age) := deathStage elapsed
    let cases := FieldDomains.creatures
    return {base with subject := .death k age, value := creatureName k, index := cases.idxOf k,
                      count := cases.length, exhaustive := true}
  | .motion =>
    let t := flightTick elapsed
    let m := flightTrace[t]!
    return {base with subject := .flight t,value := s!"({m.x}, {m.y}, {m.z})", index := t, count := flightTrace.size}
  | .boat => return {base with subject := .boat,value := "Boat hull",count := 1}
  | .furnace =>
    let (subject,value) := fishExample elapsed
    return {base with subject,value,count := cookingTrace.size,index := (elapsed/480)%cookingTrace.size}
  | .cart => return {base with subject := .cart,value := "Minecart",count := 1}
  | .pos =>
    if topic == some .grazing && span.binderName == "q" then
      let i := (elapsed/800)%grazingExamples.size
      let (subject,_,value) := grazingExamples[i]!
      return {base with subject,value,index := i,count := grazingExamples.size}
    let p := session.player
    let points := #[p,{p with y := p.y-1},{p with x := p.x+1},{p with z := p.z-1}]
    let i := frame % points.size
    let q := points[i]!
    return {base with value := s!"({q.x}, {q.y}, {q.z})", index := i, count := points.size}
  | .nat =>
    if topic == some .detector && span.binderName == "tick" then
      let i := (elapsed/160)%detectorFrames.size
      return {base with subject := detectorFrames[i]!.1,value := toString i,index := i,count := detectorFrames.size}
    if topic == some .spawner && span.binderName == "nearby" then
      let i := (elapsed/900)%spawnerExamples.size
      let (subject,value) := spawnerExamples[i]!
      return {base with subject,value,index := i,count := spawnerExamples.size}
    if topic == some .creatures then
      let (kind,age) := deathStage elapsed
      return {base with subject := .death kind age,value := toString age,index := age,count := DeathPose.lifetime+1}
    let values := #[0,1,2,3,8,16,64,1000]
    let i := frame % values.size
    return {base with value := toString values[i]!, index := i, count := values.size}
  | .session =>
    return {base with value := s!"This world: HP {session.health}", count := 1}
  | .other => return {base with value := span.typeText}

def spanAt (statement : TheoremText.Statement) (atChar : Nat) : Option TheoremText.Span :=
  statement.spans.foldl (init := none) fun best h =>
    if h.start ≤ atChar && atChar < h.stop &&
        best.all (fun previous => h.stop-h.start < previous.stop-previous.start) then some h
    else best

end Voxel.Native.FieldInspector
