import Voxel.TallGrass
import Voxel.CollisionView
import Voxel.Workbench
import Voxel.FirstPerson

namespace Voxel.Ground

private def shade (b : Block) : Bool := b != .air && !b.seeThrough

def openSky (w : World) (p : Pos) (blocks : Block → Bool := shade) : Bool := Id.run do

  if p.y < w.floorLevel || w.generator.isNether then return false
  for dy in [:((w.ceiling-p.y).toNat)] do
    if blocks (w.get {p with y := p.y+1+dy}) then return false
  for (k,c) in w.chunks do
    if k.1 == p.x/16 && k.2.2 == p.z/16 && 16*k.2.1+15 > max w.ceiling p.y then
      for i in [:16] do
        let y := 16*k.2.1+(i:Int)
        if y > max w.ceiling p.y then
          if let some b := c[256*(p.z%16)+16*(i:Int)+p.x%16]? then
            if blocks b then return false
  return true

private def donor (w : World) (p : Pos) : Bool := Id.run do
  for dx in [-1,0,1] do
    for dz in [-1,0,1] do
      for dy in [-1,0,1,2,3] do
        let n : Pos := ⟨p.x+dx,p.y+dy,p.z+dz⟩
        if w.get n == .grass && !(shade (w.get {n with y := n.y+1})) then return true
  return false

def growth (w : World) (p : Pos) (sun : Nat) : Block :=
  match w.get p with
  | .dirt => if sun ≥ 600 && !shade (w.get {p with y := p.y+1}) && openSky w p && donor w p then .grass else .dirt
  | .grass => if shade (w.get {p with y := p.y+1}) then .dirt else .grass
  | b => b

def edit (s : Session) (p : Pos) (b : Block) : Session :=
  if s.game.world.get p == b then s else
    {s.notifyRailNeighbors p with game := {s.game with world := s.game.world.set p b}, groundRevision := s.groundRevision+1}

private def column (s : Session) (p : Pos) (sun : Nat) : Session :=
  (List.range 11).foldl (fun v i =>
    let q := {p with y := p.y+(i:Int)-5}
    edit v q (growth v.game.world q sun)) s

def tick (s : Session) : Session :=
  if s.worldTime%4 != 0 || s.health == 0 then s else
    let n := ((s.worldTime/4)*37)%169
    let p := (s.body.getD (Physics.spawn s.player)).cell
    column s ⟨p.x+(n%13:Int)-6,p.y,p.z+(n/13:Int)-6⟩ (Daylight.ratio (Daylight.luantiTime s.worldTime))

theorem growth_passable (w : World) (p : Pos) (sun : Nat) :
    (growth w p sun).passable = (w.get p).passable := by
  cases hb : w.get p <;> simp only [growth,hb] <;> try rfl
  all_goals split <;> rfl

theorem growth_collision (w : World) (p : Pos) (sun : Nat) (body : Physics.Body) :
    Physics.canOccupy (w.set p (growth w p sun)) body = Physics.canOccupy w body :=
  by
    apply CollisionView.write_body w p _ (growth_passable w p sun)
    intro _
    cases hb : w.get p <;> simp only [growth,hb] <;> try rfl
    all_goals split <;> rfl

private theorem edit_safe (s : Session) (p : Pos) (b : Block)
    (ok : b.passable = (s.game.world.get p).passable) (h : s.WellFormed) : (edit s p b).WellFormed := by
  unfold edit
  split
  · exact h
  · exact ⟨h.addressed.set p b, (CollisionView.write _ _ _ ok).standing s.player |>.trans h.standing,
           h.slotValid,h.aimMin,h.aimMax⟩

theorem tick_safe (s : Session) (h : s.WellFormed) : (tick s).WellFormed := by
  unfold tick
  split
  · exact h
  · unfold column
    apply List.foldlRecOn
    · exact h
    · intros
      apply edit_safe _ _ _ (growth_passable ..)
      assumption

def irrigated (w : World) (p : Pos) : Bool := Id.run do
  for x in [:9] do
    for z in [:9] do
      for y in [:2] do
        if (w.get ⟨p.x+x-4,p.y+y,p.z+z-4⟩).isWater then return true
  return false

def nearby (s : Session) (p : Pos) : Bool :=
  let b := (s.body.getD (Physics.spawn s.player)).cell
  (p.x/16-b.x/16).natAbs ≤ 9 && (p.z/16-b.z/16).natAbs ≤ 9

private def updatePlot (s : Session) (plot : Pos × Fin 8) : Session := Id.run do
  let (p,m) := plot
  let erase := fun (s : Session) => {s with farmland := s.farmland.filter (fun q => q.1 != p)}
  if s.game.world.get p != .farmland then return erase s
  if !nearby s p then return s
  let covered := !(s.game.world.get {p with y := p.y+1}).passable
  if !covered && (!FarmRules.selected p s.farmTime || FarmRules.roll p s.farmTime 1 5 != 0) then return s
  let level := if covered then none else
    FarmRules.moistureStep m true (irrigated s.game.world p) (s.crops.any (fun q => q.1 == p))
  match level with
  | none => return erase (edit s p .dirt)
  | some n =>
    if n == m then return s
    return {s with
      farmland := s.farmland.map (fun q => if q.1 == p then (p,n) else q)
      groundRevision := s.groundRevision+(if (m.val == 0) != (n.val == 0) then 1 else 0)}

def farmTick (s : Session) : Session :=
  if s.health == 0 || (s.worldTime%5 != 2 && s.worldTime%5 != 4) then s else
    s.farmland.foldl updatePlot {s with farmTime := s.farmTime+1}

private theorem updatePlot_safe (s : Session) (plot : Pos × Fin 8) (h : s.WellFormed) :
    (updatePlot s plot).WellFormed := by
  rcases plot with ⟨p,m⟩
  unfold updatePlot
  simp only [Id.run, pure, Pure.pure]
  split
  · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
  · rename_i soil
    have soil : s.game.world.get p = .farmland := by simpa using soil
    split <;> try exact h
    split <;> try exact h
    split
    · have ok := edit_safe s p .dirt (by rw [soil]; decide) h
      exact ⟨ok.addressed,ok.standing,ok.slotValid,ok.aimMin,ok.aimMax⟩
    · split <;> exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

theorem farmTick_safe (s : Session) (h : s.WellFormed) : (farmTick s).WellFormed := by
  unfold farmTick
  split
  · exact h
  · rw [← Array.foldl_toList]
    apply List.foldlRecOn
    · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
    · intros
      apply updatePlot_safe <;> assumption

structure GrowthFacts where
  dirt : Bool
  bright : Bool
  uncovered : Bool
  sky : Bool
  adjacentGrass : Bool
  deriving BEq, Repr

def observe (w : World) (p : Pos) (sun : Nat) : GrowthFacts :=
  ⟨w.get p == .dirt, decide (sun ≥ 600), !shade (w.get {p with y := p.y+1}), openSky w p, donor w p⟩

def GrowthFacts.spreads (v : GrowthFacts) :=
  v.dirt && v.bright && v.uncovered && v.sky && v.adjacentGrass

theorem spread_exact (w : World) (p : Pos) (sun : Nat) :
    (w.get p == .dirt && growth w p sun == .grass) = (observe w p sun).spreads := by
  by_cases hd : w.get p = .dirt
  · simp only [hd,beq_self_eq_true,Bool.true_and,observe,GrowthFacts.spreads,growth]
    generalize decide (sun ≥ 600) = day
    generalize shade (w.get {p with y := p.y+1}) = roof
    generalize openSky w p = sky
    generalize donor w p = seed
    cases day <;> cases roof <;> cases sky <;> cases seed <;> decide
  · have no : (w.get p == .dirt) = false := by simpa using hd
    simp [observe,GrowthFacts.spreads,no]

end Voxel.Ground

namespace Voxel.Farming

def useAt (s : Session) (p : Pos) (bottom : Bool := false) : Session :=
  let b := s.game.world.get p
  let clear := s.game.world.get {p with y := p.y+1} == .air && !TallGrass.present s p
  if s.health > 0 && s.inReach p && Tools.isHoe (Workbench.hotbarStack s).name &&
      (b == .dirt || (b == .grass && clear && !bottom)) then
    let next := Ground.edit s p .farmland
    {next with
      crafting := (Workbench.wearPick s).crafting
      farmland := (s.farmland.filter (fun q => q.1 != p)).push (p,0)
      message := "Tilled soil."}
  else s

def useAim (s : Session) (yaw pitch : Int) : Session :=
  match crosshairFrom s.game.world (s.body.getD (Physics.spawn s.player)).eye yaw pitch with
  | some (p,adjacent) => useAt s p (adjacent.y < p.y)
  | none => s

end Voxel.Farming
