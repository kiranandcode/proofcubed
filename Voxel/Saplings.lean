import Voxel.Crops
import Voxel.Survival
import Voxel.Arbor

namespace Voxel.Saplings

open Arbor (Species)

def item := "default:sapling"

def itemOf : Species → String
  | .oak => item | .spruce => "default:pine_sapling" | .birch => "default:aspen_sapling"

def speciesOf? (name : String) : Option Species :=
  [Species.oak, .spruce, .birch].find? (itemOf · == name)

theorem speciesOf_itemOf (s : Species) : speciesOf? (itemOf s) = some s := by
  cases s <;> decide

def species (s : Session) (soil : Pos) : Species :=
  ((s.saplingSpecies.find? (·.1 == soil)).map (·.2)).getD .oak

def remove (s : Session) (soil : Pos) : Session :=
  {s with saplings := s.saplings.filter (·.1 != soil), saplingSpecies := s.saplingSpecies.filter (·.1 != soil)}

private def setReady (s : Session) (soil : Pos) (ready : Bool) : Session :=
  {s with saplings := s.saplings.map fun old => if old.1 == soil then (soil,ready) else old}

private def release (s : Session) (soil : Pos) : Session :=
  {(remove s soil).notifyRailNeighbors (Crops.above soil) with drops := Drops.spawn s.drops (Crops.above soil) (itemOf (species s soil)) 1}

private def openCell (s : Session) (p : Pos) : Bool :=
  let support := {p with y := p.y-1}
  !s.hasTorch p && !s.rails.has p && (s.circuit.at? support).isNone && !s.crops.any (·.1 == support)

private def supported (s : Session) (p : Pos) : Bool :=
  let ground := s.game.world.get p
  let cell := Crops.above p
  (ground == .dirt || ground == .grass || ground == .farmland) && s.game.world.get cell == .air && openCell s cell

def useAt (s : Session) (hit cell : Pos) : Option Session := do
  let support := {cell with y := cell.y-1}
  let stack := Workbench.hotbarStack s
  guard (s.health > 0 && s.inReach hit && stack.count > 0)
  let kind ← speciesOf? stack.name
  let adjacent := (hit.x-cell.x).natAbs+(hit.y-cell.y).natAbs+(hit.z-cell.z).natAbs == 1
  if !adjacent || !s.inReach support || !supported s support || s.hasSapling support then return s
  let cleared := if TallGrass.present s support then s.clearedGrass.push support else s.clearedGrass
  let consumed := Workbench.consumeSelected s
  return {consumed.notifyRailNeighbors cell with
    saplings := s.saplings.push (support,false), clearedGrass := cleared
    saplingSpecies := if kind == .oak then s.saplingSpecies else s.saplingSpecies.push (support,kind)
    groundRevision := s.groundRevision + (if cleared.size != s.clearedGrass.size then 1 else 0), message := "Planted sapling."}

def uproot (s : Session) (p : Pos) : Session :=
  if s.health > 0 && s.inReach p && s.hasSapling p then release s p else s

def aimed (s : Session) (yaw pitch : Int) : Option Pos := Id.run do
  let eye := (Survival.body s).eye
  let mut best : Option (Pos × Rat) := none
  for (p,_) in s.saplings do
    if s.inReach p then
      let y := (p.y+1)*1000
      if let some t := Sight.hitBox s.game.world eye yaw pitch Sight.blockReachMm (p.x*1000+100,y,p.z*1000+100)
          (p.x*1000+900,y+800,p.z*1000+900) then
        if best.all (fun prior => t < prior.2) then best := some (p,t)
  return best.map Prod.fst

def mesh (s : Session) (anchor : Pos) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for (p,_) in s.saplings do
    if (p.x-anchor.x).natAbs > 40 || (p.z-anchor.z).natAbs > 40 then continue
    let some uv := Geometry.itemSpriteUV (itemOf (species s p)) | continue
    let x := (p.x-anchor.x).toInt64.toFloat
    let y := (p.y+1-anchor.y).toInt64.toFloat
    let z := (p.z-anchor.z).toInt64.toFloat
    for (a,b) in [(0.05,0.95),(0.95,0.05)] do
      out := Geometry.quad out ⟨x+a,y+1,z+0.05⟩ ⟨x+b,y+1,z+0.95⟩ ⟨x+b,y,z+0.95⟩ ⟨x+a,y,z+0.05⟩ uv
  return out

inductive Update where | wait | mature | grow deriving BEq, Repr

def stage (ready : Bool) (light roll : Nat) : Update :=
  if light < 9 || roll != 0 then .wait else if ready then .grow else .mature

theorem growth_requires (ready : Bool) (light roll : Nat) (h : stage ready light roll = .grow) :
    ready = true ∧ light ≥ 9 ∧ roll = 0 := by
  unfold stage at h
  split at h <;> simp_all

theorem immature_never_grows (light roll : Nat) : stage false light roll ≠ .grow := by
  unfold stage; split <;> simp

private def guarded (s : Session) (q : Pos) : Bool :=
  !openCell s q || s.hasSapling {q with y := q.y-1} || s.chests.any (·.1 == q) || s.furnaces.any (·.1 == q)

def grow (s : Session) (soil : Pos) (rng : JavaRandom.RNG) : Option (Array (Pos × Block)) := Id.run do
  let root := Crops.above soil
  let kind := species s soil
  let stem : Block := match kind with | .oak => .wood | .spruce => .spruceWood | .birch => .birchWood
  let crown : Block := match kind with | .oak => .leaves | .spruce => .spruceLeaves | .birch => .birchLeaves
  let height := (if kind == .spruce then 6 else 4) + rng % 3
  let mut edits := #[]
  for y in [:height+2] do
    let radius := if y < height-3 then 0 else if y == height+1 then 1 else if kind == .spruce then 1+(height-y)%3 else 2
    for i in [:2*radius+1] do for j in [:2*radius+1] do
      let dx := (i : Int)-radius
      let dz := (j : Int)-radius
      if dx.natAbs+dz.natAbs > radius+1 then continue
      let q := Pos.mk (root.x+dx) (root.y+y) (root.z+dz)
      if (q != root && guarded s q) || s.game.world.get q != .air then return none
      edits := edits.push (q,if dx == 0 && dz == 0 && y < height then stem else crown)
  return some edits

private def commit (s : Session) (p : Pos) (edits : Array (Pos × Block)) : Session :=
  let w := edits.foldl (fun world (q,b) => world.set q b) s.game.world
  if canStand w s.player && Physics.canOccupy w (Survival.body s) then
    {remove s p with game := {s.game with world := w}, groundRevision := s.groundRevision+1}
  else setReady s p false

private theorem commit_safe (s : Session) (p : Pos) (edits : Array (Pos × Block)) (hs : s.WellFormed) :
    (commit s p edits).WellFormed := by
  unfold commit
  dsimp only
  split
  · rename_i safe
    have good := Bool.and_eq_true_iff.mp safe
    refine ⟨?_,good.1,hs.slotValid,hs.aimMin,hs.aimMax⟩
    rw [← Array.foldl_toList]
    apply List.foldlRecOn
    · exact hs.addressed
    · intros; apply World.WellAddressed.set; assumption
  · exact ⟨hs.addressed,hs.standing,hs.slotValid,hs.aimMin,hs.aimMax⟩

def advance (s : Session) (p : Pos) (ready : Bool) (light roll : Nat) (rng : JavaRandom.RNG) : Session :=
  match stage ready light roll with
  | .wait => s
  | .mature => setReady s p true
  | .grow => match grow s p rng with
    | some edits => commit s p edits
    | none => setReady s p false

def attempt (s : Session) (p : Pos) (light : Nat) (rng : JavaRandom.RNG) : Session :=
  match s.saplings.find? (·.1 == p) with
  | none => s
  | some (_,ready) =>
    let draw := JavaRandom.bounded 30 rng
    advance s p ready light draw.1 draw.2

private theorem setReady_safe (s : Session) (p : Pos) (r : Bool) (hs : s.WellFormed) : (setReady s p r).WellFormed :=
  ⟨hs.addressed,hs.standing,hs.slotValid,hs.aimMin,hs.aimMax⟩

private theorem advance_safe (s : Session) (p : Pos) (ready : Bool) (light roll : Nat) (rng : JavaRandom.RNG)
    (hs : s.WellFormed) : (advance s p ready light roll rng).WellFormed := by
  unfold advance
  repeat' split
  all_goals first | apply commit_safe; exact hs | apply setReady_safe; exact hs | exact hs

private theorem attempt_safe (s : Session) (p : Pos) (light : Nat) (rng : JavaRandom.RNG) (hs : s.WellFormed) :
    (attempt s p light rng).WellFormed := by
  unfold attempt
  split
  · exact hs
  · apply advance_safe; exact hs

def tickRandom (p : Pos) (time : Nat) : JavaRandom.RNG :=
  JavaRandom.seed (FarmRules.roll p time 74 (2^31) * 2^31 + FarmRules.roll p time 75 (2^31))

private def update (s : Session) (entry : Pos × Bool) : Session := Id.run do
  let p := entry.1
  if !supported s p then return release s p
  if !(s.worldTime%5 == 3 || s.worldTime%5 == 0) || !Ground.nearby s p || !FarmRules.selected (Crops.above p) s.farmTime then return s
  let (survives,light) := Crops.lighting s p
  if !survives then return release s p
  return attempt s p light (tickRandom p s.farmTime)

def tick (s : Session) := s.saplings.foldl update s

private theorem release_safe (s : Session) (p : Pos) (hs : s.WellFormed) : (release s p).WellFormed :=
  ⟨hs.addressed,hs.standing,hs.slotValid,hs.aimMin,hs.aimMax⟩

private theorem update_safe (s : Session) (ent : Pos × Bool) (hs : s.WellFormed) :
    (update s ent).WellFormed := by
  unfold update
  simp only [Id.run, pure, Pure.pure]
  repeat' split
  all_goals first | apply attempt_safe; exact hs | apply release_safe; exact hs | exact hs

theorem tick_safe (s : Session) (hs : s.WellFormed) : (tick s).WellFormed := by
  unfold tick
  rw [← Array.foldl_toList]
  apply List.foldlRecOn
  · exact hs
  · intros; apply update_safe; assumption

theorem advance_declined (s : Session) (p : Pos) (ready : Bool) (light roll : Nat) (rng : JavaRandom.RNG)
    (h : grow s p rng = none) : (advance s p ready light roll rng).game.world = s.game.world := by
  unfold advance
  repeat' split <;> simp_all [setReady]

end Voxel.Saplings
