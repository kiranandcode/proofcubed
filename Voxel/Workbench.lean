import Voxel.Slots
import Voxel.Session
import Voxel.Luanti

namespace Voxel.Workbench
open Crafting

def blockFor (name : String) : Option Block := materials.find? (fun b => nodeName b == name)

private def legacyCount (s : Session) (name : String) : Nat :=
  if name == "default:apple" then s.apples else
  match blockFor name with
  | some b => s.game.inventory b
  | none => ((s.crafting.extra.find? (·.name == name)).map (·.count)).getD 0

private def legacyStacks (s : Session) : List Stack :=
  (materials.toList.map fun b => Stack.of (nodeName b) (s.game.inventory b)) ++
  [Stack.of "default:apple" s.apples] ++ s.crafting.extra

private def legacyWear (s : Session) (name : String) : Nat :=
  if name == "default:pick_wood" then s.pickWear else if name == "default:pick_stone" then s.stoneWear else 0

def layout (s : Session) : WorkbenchState := Id.run do
  if s.crafting.slots.size == Slots.size then return s.crafting
  let mut slots := Slots.blank
  let mut pending := #[]
  for (v,i) in (legacyStacks s).zipIdx do
    if v.count == 0 then continue
    if i < materials.size && i < Slots.size then
      let n := min v.count (Slots.capacity v)
      slots := slots.set! i (Slots.withCount v n)
      if v.count > n then pending := pending.push (Slots.withCount v (v.count-n))
    else
      let wear := legacyWear s v.name
      if wear > 0 then pending := pending.push {v with wear, count := 1}
      let remaining := if wear > 0 then v.count-1 else v.count
      if remaining > 0 then pending := pending.push {v with count := remaining}
  let mut cells := s.crafting.cells
  for (v,i) in cells.toList.zipIdx do
    let cap := Slots.capacity v
    if v.count > cap then
      cells := cells.set! i (Slots.withCount v cap)
      pending := pending.push (Slots.withCount v (v.count-cap))
  let mut overflow := #[]
  for v in pending do
    let (next,rest) := Slots.insert slots v
    slots := next
    if rest.count > 0 then overflow := overflow.push rest
  return {s.crafting with slots, cells, overflow, hotbar := min s.slot 8, ingredient := s.crafting.ingredient % Slots.size}

def items (s : Session) : Array Stack := (layout s).slots

theorem items_fields (s t : Session) (inventory : s.game.inventory = t.game.inventory)
    (crafting : s.crafting = t.crafting) (apples : s.apples = t.apples)
    (pickWear : s.pickWear = t.pickWear) (stoneWear : s.stoneWear = t.stoneWear) : items s = items t := by
  have stacks : legacyStacks s = legacyStacks t := by simp [legacyStacks,inventory,crafting,apples]
  have wearing : legacyWear s = legacyWear t := by
    funext name
    simp [legacyWear,pickWear,stoneWear]
  by_cases ready : (t.crafting.slots.size == Slots.size) = true <;>
    simp only [items,layout,crafting,stacks,wearing,ready,Bool.false_eq_true,↓reduceIte,Id.run,bind,pure]

def hotbarStack (s : Session) : Stack := let w := layout s; w.slots[w.hotbar]?.getD {}
def count (s : Session) (name : String) : Nat :=
  (items s).foldl (fun n v => if v.name == name then n + v.count else n) 0

private def totals (slots : Array Stack) : List Stack := slots.foldl (fun prior s =>
  if s.count == 0 then prior else
    if prior.any (·.name == s.name) then
      prior.map fun p => if p.name == s.name then {p with count := p.count+s.count} else p
    else prior ++ [Stack.of s.name s.count]) []

private def commit (s : Session) (w : WorkbenchState) : Session := Id.run do
  let mut inv := s.game.inventory
  let mut apples := 0
  let mut extra := []
  for b in materials do inv := inv.set b 0
  for v in totals w.slots do
    if let some b := blockFor v.name then inv := inv.set b v.count
    else if v.name == "default:apple" then apples := v.count
    else extra := extra ++ [v]
  let selected := w.slots[w.hotbar]?.getD {}
  let slot := if let some b := blockFor selected.name then (materials.toList.idxOf b) else s.slot
  let wear := fun name => if selected.name == name then selected.wear
    else ((w.slots.find? (·.name == name)).map (·.wear)).getD 0
  return {s with game := {s.game with inventory := inv}, crafting := {w with extra}, apples, slot,
                 pickWear := wear "default:pick_wood", stoneWear := wear "default:pick_stone"}

def replaceSlots (s : Session) (slots : Array Stack) (held : Stack) : Session :=
  commit s {(layout s) with slots, held}

def quickMove (s : Session) (i : Nat) : Session := Id.run do
  let w := layout s
  if i ≥ Slots.size then return s
  let slot := w.slots[i]?.getD {}
  if slot.count == 0 then return s
  let hot := w.slots.extract 0 Slots.hotbarSize
  let storage := w.slots.extract Slots.hotbarSize Slots.size
  let fromHot := i < Slots.hotbarSize
  let (other,rest) := Slots.insert (if fromHot then storage else hot) slot
  if rest.count == slot.count then return s
  let packed := if fromHot then hot.set! i rest ++ other else other ++ storage.set! (i-Slots.hotbarSize) rest
  return replaceSlots s packed w.held

def clickArmour (s : Session) (i : Nat) (right shift : Bool) : Session := Id.run do
  if i ≥ 4 then return s
  let cell := s.armour[i]?.getD {}
  let w := layout s
  if shift then
    let (bag,rest) := Slots.insert w.slots cell
    return {replaceSlots s bag w.held with armour := s.armour.set! i rest}
  if !Armour.accepts i w.held then return s
  let (held,equipped) := Slots.click w.held cell right
  return {replaceSlots s w.slots held with armour := s.armour.set! i equipped}

def quickEquip (s : Session) (i : Nat) : Session := Id.run do
  let w := layout s
  let cell := w.slots[i]?.getD {}
  let some (p,_) := Armour.identify cell.name | return quickMove s i
  if cell.count != 1 || (s.armour[p.index]?.getD {}).count > 0 then return quickMove s i
  return {replaceSlots s (w.slots.set! i {}) w.held with armour := s.armour.set! p.index cell}

def syncSlots (s : Session) : Session := commit s (layout s)

def selectHotbar (s : Session) (i : Nat) : Session :=
  if i < Slots.hotbarSize then commit s {(layout s) with hotbar := i} else s

def pickup (s : Session) (v : Stack) : Session × Nat :=
  if v.count == 0 || v.name.isEmpty then (s,0) else
    let w := layout s
    let (slots,rest) := Slots.insert w.slots v
    if rest.count == v.count then (s,0)
    else (commit s {w with slots}, v.count-rest.count)

theorem pickup_slots (s : Session) (v : Stack) (ok : 0 < (pickup s v).2) :
    (pickup s v).1.crafting.slots = (Slots.insert (items s) v).1 ∧
    (pickup s v).2 = v.count - (Slots.insert (items s) v).2.count := by
  by_cases invalid : (v.count == 0 || v.name.isEmpty) = true
  · simp [pickup,invalid] at ok
  by_cases full : ((Slots.insert (layout s).slots v).2.count == v.count) = true
  · simp [pickup,invalid,full] at ok
  · simp only [pickup,invalid,full]; exact ⟨rfl,rfl⟩

theorem pickup_zero (s : Session) (v : Stack)
    (bound : (Slots.insert (layout s).slots v).2.count ≤ v.count) (zero : (pickup s v).2 = 0) :
    (pickup s v).1 = s := by
  by_cases invalid : (v.count == 0 || v.name.isEmpty) = true
  · simp [pickup,invalid]
  by_cases full : ((Slots.insert (layout s).slots v).2.count == v.count) = true
  · simp [pickup,invalid,full]
  · simp only [pickup,invalid,full] at zero
    change v.count - (Slots.insert (layout s).slots v).2.count = 0 at zero
    simp only [beq_iff_eq] at full
    omega

def add (s : Session) (v : Stack) : Session :=
  let (next,n) := pickup s v
  if n == v.count then next else {s with message := "Inventory full."}

def takeSelected (s : Session) (all : Bool) : Session × Stack :=
  let w := layout s
  let cell := w.slots[w.hotbar]?.getD {}
  let n := if all then cell.count else min 1 cell.count
  if n == 0 then (s,{}) else
    (commit s {w with slots := w.slots.set! w.hotbar (Slots.withCount cell (cell.count-n))},Slots.withCount cell n)

def consumeSelected (s : Session) : Session := (takeSelected s false).1

def throwCursor (s : Session) (right : Bool) : Session :=
  let held := s.crafting.held
  if s.health == 0 || held.count == 0 || held.name.isEmpty then s else
    let n := if right then 1 else held.count
    let body := s.body.getD (Physics.spawn s.player)
    {s with crafting := {s.crafting with held := Slots.withCount held (held.count-n)},
            drops := Drops.toss s.drops body s.yaw s.pitch s.worldTime {held with count := n}}

def stowHeld (s : Session) : Session × Stack :=
  let w := layout s
  if w.held.count == 0 then (s,{}) else
    let (slots,remaining) := Slots.insert w.slots w.held
    (commit s {w with slots, held := {}},remaining)

def wearPick (s : Session) (amount : Nat := 1) : Session := Id.run do
  let w := layout s
  let pick := w.slots[w.hotbar]?.getD {}
  let duration := Slots.durability pick.name
  if duration == 0 || pick.count == 0 || amount == 0 then return s
  let broken := pick.wear+amount ≥ duration
  let item := if broken then {} else {pick with wear := pick.wear+amount}
  let next := commit s {w with slots := w.slots.setIfInBounds w.hotbar item}
  return if broken then {next with message := "Tool broke."} else next

private def debit (w : WorkbenchState) (name : String) (n : Nat) : Option WorkbenchState := Id.run do
  let mut slots := w.slots
  let mut remaining := n
  for i in w.hotbar :: ((List.range w.slots.size).erase w.hotbar) do
    if remaining == 0 then break
    let v := slots[i]!
    if v.name == name then
      let k := min remaining v.count
      slots := slots.set! i (Slots.withCount v (v.count-k))
      remaining := remaining-k
  return if remaining == 0 then some {w with slots} else none

def spendOne (s : Session) (name : String) : Option Session :=
  (debit (layout s) name 1).map (commit s)

def projectCounts (before after : Session) : Option WorkbenchState := Id.run do
  let base := layout before
  let mut w := base
  let keys := ((legacyStacks before ++ legacyStacks after).map (·.name)).eraseDups
  for name in keys do
    let spent := legacyCount before name - legacyCount after name
    if spent > 0 then
      let some next := debit w name spent | return none
      w := next
  for name in keys do
    let added := legacyCount after name - legacyCount before name
    if added > 0 then
      let (next,rest) := Slots.insert w.slots (Stack.of name added)
      if rest.count != 0 then return none
      w := {w with slots := next}
  return some {w with extra := after.crafting.extra}

def reconcile (before after : Session) : Session :=
  match projectCounts before after with
  | none => {before with message := "Inventory full or ingredients unavailable."}
  | some w => commit after w

def claimOverflow (s : Session) : Session := Id.run do
  let w := layout s
  let mut slots := w.slots
  let mut overflow := #[]
  for v in w.overflow do
    let (next,rest) := Slots.insert slots v
    slots := next
    if rest.count > 0 then overflow := overflow.push rest
  return commit s {w with slots, overflow}

def gridWidth (s : Session) : Nat := if s.atBench then 3 else 2

def cellOnGrid (width i : Nat) : Bool := i%3 < width && i/3 < width

def fitsGrid (s : Session) : Bool :=
  let width := gridWidth s
  (List.range s.crafting.cells.size).all fun i =>
    s.crafting.cells[i]!.count == 0 || cellOnGrid width i

def cursorBy (s : Session) (dx dy : Int) : Session :=
  let edge : Int := gridWidth s - 1
  let x := (max 0 (min edge ((s.crafting.cursor % 3 : Nat) + dx))).toNat
  let y := (max 0 (min edge ((s.crafting.cursor / 3 : Nat) + dy))).toNat
  {s with crafting := {s.crafting with cursor := 3*y+x}}

def nextIngredient (s : Session) : Session :=
  {s with crafting := {s.crafting with ingredient := (s.crafting.ingredient+1) % Slots.size}}

def reserve (s : Session) : Session := Id.run do
  if s.health == 0 then return s
  let w := layout s
  if !cellOnGrid (gridWidth s) w.cursor then return s
  let i := w.ingredient % Slots.size
  let some cell := w.cells[w.cursor]? | return s
  let (rest,next) := Slots.transfer w.slots[i]! cell 1
  return commit s {w with slots := w.slots.set! i rest, cells := w.cells.set! w.cursor next}

def refund (s : Session) : Session := Id.run do
  if s.health == 0 then return s
  let w := layout s
  let some cell := w.cells[w.cursor]? | return s
  let (slots,rest) := Slots.insert w.slots cell
  return commit s {w with slots, cells := w.cells.set! w.cursor rest}

def preview (s : Session) : Option Result :=
  if fitsGrid s then craft survivalGame s.crafting.cells else none

theorem preview_fits (s : Session) (result : Result) (ok : preview s = some result) :
    fitsGrid s = true := by
  unfold preview at ok
  split at ok <;> simp_all

theorem personal_support (s : Session) (available : preview s = some result) (away : s.atBench = false)
    (i : Nat) (index : i < s.crafting.cells.size) (occupied : s.crafting.cells[i]!.count ≠ 0) :
    i % 3 < 2 ∧ i / 3 < 2 := by
  have fit := preview_fits s _ available
  have atCell := List.all_eq_true.mp fit i (List.mem_range.mpr index)
  simpa [occupied, cellOnGrid, gridWidth, away] using atCell

def quickGrid (s : Session) (i : Nat) : Session := Id.run do
  if s.health == 0 || !cellOnGrid (gridWidth s) i then return s
  let w := layout s
  let some cell := w.cells[i]? | return s
  let (slots,rest) := Slots.insertPack w.slots cell false
  if rest.count == cell.count then return s
  return commit s {w with slots, cells := w.cells.set! i rest}

def takeRecipe (s : Session) (result : Result) (toCursor shift : Bool) : Except String Session := do
  let mut w := layout s
  let mut outputs := result.replacements
  if toCursor then
    let (rest,held) := Slots.transfer result.output w.held result.output.count
    if rest.count > 0 then throw "Clear the cursor to take this result."
    w := {w with held}
  else outputs := result.output :: outputs
  for v in outputs do
    let (slots,rest) := if shift then Slots.insertPack w.slots v true else Slots.insert w.slots v
    if rest.count > 0 then throw "Inventory full."
    w := {w with slots}
  let message := "Crafted " ++ result.output.name ++ "."
  return commit {s with game := {s.game with crafted := s.game.crafted+1}, message, earned := Milestones.record s.earned (.craft result.output.name)} {w with cells := result.cells}

def shiftResult (s : Session) (current : Result) : Session :=
  match takeRecipe s current false true with
  | .error message => {s with message}
  | .ok next =>
    match preview next with
    | some result =>
      if result.output.count < current.output.count then shiftResult next result else next
    | none => next
termination_by current.output.count

def collect (s : Session) (toCursor : Bool) (shift : Bool := false) : Session :=
  if s.health == 0 then s else
    match preview s with
    | none => {s with message := "No matching recipe."}
    | some result =>
      if shift && !toCursor then shiftResult s result else
        match takeRecipe s result toCursor shift with
        | .ok next => next
        | .error message => {s with message}

def take (s : Session) : Session := collect s false

def clickCell (s : Session) (id : Nat) (right : Bool) : Session := Id.run do
  if s.health == 0 then return s
  let w := layout s
  if id < Slots.size then
    let (held,cell) := Slots.click w.held w.slots[id]! right
    return commit s {w with held, slots := w.slots.set! id cell, ingredient := id}
  let i := id-Slots.size
  if !cellOnGrid (gridWidth s) i then return s
  let some cell := w.cells[i]? | return s
  let (held,next) := Slots.click w.held cell right
  return commit s {w with held, cells := w.cells.set! i next, cursor := i}

end Voxel.Workbench
