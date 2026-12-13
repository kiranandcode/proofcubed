import Voxel.Session

namespace Voxel.ToolMigration
open Crafting

private def split (v : Stack) : Stack × Stack :=
  if Slots.capacity v == 1 && v.wear == 0 && v.count > 1 && v.count ≤ 64 &&
      v.name != "default:pick_wood" && v.name != "default:pick_stone" then
    ({v with count := 1},{v with count := v.count-1})
  else (v,{})

private def separate (xs : Array Stack) (affected : String → Bool) : Array Stack × Array Stack :=
  xs.foldl (fun (cells,pending) v =>
    let (cell,rest) := if affected v.name then split v else (v,{})
    (cells.push cell, if rest.count > 0 then pending.push rest else pending)) (#[],#[])

private def distribute (cells pending : Array Stack) : Array Stack × Array Stack :=
  pending.foldl (fun (xs,overflow) item =>
    let (slots,rest) := Slots.insert xs item
    (slots, if rest.count > 0 then overflow.push rest else overflow)) (cells,#[])

def migrate (saved : Save) (affected : String → Bool := fun _ => true) : Save := Id.run do
  let mut w := saved.crafting
  if !w.slots.isEmpty then
    let (bag,inBag) := separate w.slots affected
    let (grid,inGrid) := separate w.cells affected
    let (held,inHand) := if affected w.held.name then split w.held else (w.held,{})
    let pending := if inHand.count > 0 then (inBag++inGrid).push inHand else inBag++inGrid
    let (slots,overflow) := distribute bag pending
    w := {w with slots,cells := grid,held,overflow := w.overflow++overflow}
  let mut drops := saved.drops
  let mut chests := #[]
  for (p,slots) in saved.chests do
    let (cells,pending) := separate slots affected
    let (fixed,loose) := distribute cells pending
    drops := ChestSpill.spill p loose drops
    chests := chests.push (p,fixed)
  let mut furnaces := #[]
  for (p,f) in saved.furnaces do
    let (cells,pending) := separate f.cells affected
    drops := ChestSpill.spill p pending drops
    furnaces := furnaces.push (p,{f with input := cells[0]!,fuel := cells[1]!,output := cells[2]!})
  return {saved with crafting := w,chests,furnaces,drops}

def expandedTool (name : String) : Bool :=
  (Tools.identify name).any fun (kind,material) => kind == .shovel || material == .gold || material == .diamond

private def convertWear (name : String) (wear : Nat) : Except String Nat := do
  let some (kind,mat) := Tools.identify name | return wear
  if kind == .shovel then return wear
  let oldLast := match mat with | .wood => 29 | .stone => 89 | .steel => 249 | .gold | .diamond => 0
  if oldLast == 0 then return wear
  if wear > oldLast then throw ("Invalid legacy tool wear: " ++ name)
  return wear * (Tools.durability name - 1) / oldLast

private def convertStack (v : Stack) : Except String Stack := do
  return {v with wear := ← convertWear v.name v.wear}

def upgradeWear (s : Save) : Except String Save := do
  if s.durabilityVersion == 2 then return s
  let migrateShears := fun saved => migrate saved (· == "overworld:shears")
  if s.durabilityVersion == 1 then return migrateShears {s with durabilityVersion := 2}
  if s.durabilityVersion != 0 then throw "Unsupported tool durability version"
  let w := s.crafting
  let crafting := {w with
    slots := ← w.slots.mapM convertStack, held := ← convertStack w.held,
    cells := ← w.cells.mapM convertStack, overflow := ← w.overflow.mapM convertStack,
    extra := ← w.extra.mapM convertStack}
  let chests ← s.chests.mapM fun (p,slots) => do return (p, ← slots.mapM convertStack)
  let furnaces ← s.furnaces.mapM fun (p,f) => do
    let f := {f with input := ← convertStack f.input, fuel := ← convertStack f.fuel, output := ← convertStack f.output}
    return (p,f)
  let drops ← s.drops.mapM fun d => do return {d with wear := ← convertWear d.name d.wear}
  return migrateShears {s with
    durabilityVersion := 2, crafting, chests, furnaces, drops,
    pickWear := ← convertWear "default:pick_wood" (min 29 s.pickWear),
    stoneWear := ← convertWear "default:pick_stone" (min 89 s.stoneWear)}

end Voxel.ToolMigration
