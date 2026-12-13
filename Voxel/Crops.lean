import Voxel.Ground
import Voxel.Drops
import Voxel.TorchLight

namespace Voxel.Crops

def seeds := "farming:seed_wheat"
def wheat := "farming:wheat"
def bread := "farming:bread"

def above (p : Pos) : Pos := {p with y := p.y+1}

def viable (w : World) (p : Pos) : Bool :=
  w.get p == .farmland && w.get (above p) == .air

abbrev irrigated := Ground.irrigated

def nextAge (age : Fin 8) : Fin 8 := FarmRules.ageStep age 15 0

theorem nextAge_matures (age : Fin 8) : age.val ≤ (nextAge age).val ∧
    ((nextAge age).val = age.val ↔ age.val = 7) := by
  have := age.isLt
  simp [nextAge,FarmRules.ageStep]
  omega

def seedRoll (p : Pos) (tick trial : Nat) : Fin 15 :=
  ⟨FarmRules.roll p tick (10+trial) 15,Nat.mod_lt _ (by decide)⟩

def harvestCount (p : Pos) (time : Nat) (age : Fin 8) : Nat :=
  FarmRules.seedsDropped age (seedRoll p time 0) (seedRoll p time 1) (seedRoll p time 2)

def yieldDrops (items : Array Drops.Item) (p : Pos) (age : Fin 8) (time : Nat) : Array Drops.Item :=
  let out := Drops.spawn items (above p) seeds (harvestCount p time age)
  if age.val == 7 then Drops.spawn out (above p) wheat else out

def takeCrop (s : Session) (p : Pos) : Session := Id.run do
  let some i := s.crops.findIdx? (fun c => c.1 == p) | return s
  let (pos,age) := s.crops[i]!
  return {s.notifyRailNeighbors (above pos) with
    crops := s.crops.eraseIdx! i
    drops := yieldDrops s.drops pos age s.farmTime
    message := if age.val == 7 then "Harvested wheat." else "Broke wheat."}

def plant (s : Session) (p : Pos) : Session :=
  if s.health > 0 && s.inReach p && viable s.game.world p &&
      !s.hasTorch (above p) && (s.circuit.at? p).isNone && !s.rails.has (above p) &&
      !s.hasSapling p && !(s.crops.any (fun c => c.1 == p)) && (Workbench.hotbarStack s).count > 0 && (Workbench.hotbarStack s).name == seeds then
    {(Workbench.consumeSelected s).notifyRailNeighbors (above p) with crops := s.crops.push (p,0), message := "Planted wheat."}
  else s

def useAt (s : Session) (p : Pos) : Option Session := do
  guard (s.health > 0 && s.inReach p && s.game.world.get p == .farmland)
  guard ((Workbench.hotbarStack s).name == seeds)
  return plant s p

private def soilWeight (s : Session) (p : Pos) : Nat :=
  if s.game.world.get p != .farmland then 0 else
    if (s.farmland.find? (fun q => q.1 == p)).any (fun q => q.2.val > 0) then 3 else 1

def growthBound (s : Session) (p : Pos) : Nat := Id.run do
  let mut neighbors := 0
  let mut xRow := false
  let mut zRow := false
  let mut diagonal := false
  for x in [-1,0,1] do
    for z in [-1,0,1] do
      if x == 0 && z == 0 then continue
      let q := {p with x := p.x+x,z := p.z+z}
      neighbors := neighbors+soilWeight s q
      if s.crops.any (fun c => c.1 == q) then
        if x == 0 then zRow := true else if z == 0 then xRow := true else diagonal := true
  return FarmRules.growthBound (soilWeight s p) neighbors (diagonal || (xRow && zRow))

def lighting (s : Session) (p : Pos) : Bool × Nat := Id.run do
  let subtraction := Daylight.skySubtraction s.worldTime
  if Ground.openSky s.game.world p (· != .air) then
    let daylight := 15-subtraction
    let top := above (above p)
    if daylight ≥ 9 || !s.torches.any (fun t =>
        (t.cell.x-top.x).natAbs+(t.cell.y-top.y).natAbs+(t.cell.z-top.z).natAbs ≤ 13) then
      return (true,daylight)
  let soil := Geometry.sceneAnchor p
  let field := TorchLight.volume s.game.world soil s.torches
  let read := fun (q : Pos) =>
    let x := (q.x-soil.x+32).toNat; let y := (q.y-soil.y+16).toNat; let z := (q.z-soil.z+32).toNat
    field[TorchLight.fieldIndex x y z]!.toNat
  let plant := read (above p)
  let top := read (above (above p))
  return (max (plant/16) (plant%16) ≥ 8,
          Daylight.effective (top/16) (top%16) subtraction)

private def advance (s : Session) : Array (Pos × Fin 8) × Array Drops.Item := Id.run do
  if s.health == 0 || s.crops.isEmpty then return (s.crops,s.drops)
  let mut planted := #[]
  let mut drops := s.drops
  for (p,age) in s.crops do
    let selected := (s.worldTime%5 == 3 || s.worldTime%5 == 0) && Ground.nearby s p &&
      FarmRules.selected (above p) s.farmTime
    if !viable s.game.world p then
      drops := yieldDrops drops p age s.farmTime
    else if selected then
      let (survives,light) := lighting s p
      if survives then
        let roll := FarmRules.roll p s.farmTime 2 (growthBound s p)
        planted := planted.push (p,FarmRules.ageStep age light roll)
      else drops := yieldDrops drops p age s.farmTime
    else planted := planted.push (p,age)
  return (planted,drops)

def tick (s : Session) : Session :=
  let (crops,drops) := advance s
  {s with crops,drops}

def eat (s : Session) : Option Session := do
  guard ((Workbench.hotbarStack s).name == bread)
  if s.health == 0 || s.health ≥ 20 then return s
  return {(Workbench.consumeSelected s) with health := min 20 (s.health+5), message := "Ate bread."}

end Voxel.Crops

namespace Voxel.Crops

theorem tick_world (s : Session) : (tick s).game.world = s.game.world := rfl

theorem harvest_balance (items : Array Drops.Item) (p : Pos) (age : Fin 8) (time : Nat) :
    Drops.quantity (yieldDrops items p age time) =
      Drops.quantity items + harvestCount p time age + (if age.val == 7 then 1 else 0) := by
  unfold yieldDrops
  split <;> simp_all [Drops.spawn_quantity, seeds, wheat]

end Voxel.Crops
