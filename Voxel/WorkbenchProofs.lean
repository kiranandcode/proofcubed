import Voxel.SlotProofs

namespace Voxel.Workbench
open Crafting

def carriedQuantity (w : WorkbenchState) (name : String) (wear : Nat) : Nat :=
  Slots.stock w.slots name wear + Slots.stock w.cells name wear + Slots.quantity w.held name wear

private theorem update_and_click (xs : Array Stack) (i : Nat) (h : i < xs.size) (held : Stack)
    (right : Bool) (name : String) (wear : Nat) :
    let pair := Slots.click held xs[i] right
    Slots.stock (xs.set! i pair.2) name wear + Slots.quantity pair.1 name wear =
      Slots.stock xs name wear + Slots.quantity held name wear := by
  dsimp only
  have updated := Slots.stock_set xs i h (Slots.click held xs[i] right).2 name wear
  have moved := Slots.click_conserves held xs[i] right name wear
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, h, dite_true]
  omega

theorem clickCell_conserves (s : Session) (ready : s.crafting.slots.size = Slots.size)
    (id : Nat) (right : Bool) (name : String) (wear : Nat) :
    carriedQuantity (clickCell s id right).crafting name wear = carriedQuantity s.crafting name wear := by
  have original : layout s = s.crafting := by simp [layout,ready]
  unfold clickCell
  simp only [original, Id.run, pure]
  split
  · rfl
  split
  · rename_i index
    have h : id < s.crafting.slots.size := ready ▸ index
    let pair := Slots.click s.crafting.held s.crafting.slots[id]! right
    change Slots.stock (s.crafting.slots.set! id pair.2) name wear + Slots.stock s.crafting.cells name wear +
      Slots.quantity pair.1 name wear = _
    have ok := update_and_click s.crafting.slots id h s.crafting.held right name wear
    unfold carriedQuantity
    dsimp only [pair]
    rw [getElem!_pos s.crafting.slots id h]
    omega
  · split
    · rfl
    split
    · rename_i v found
      have h : id-Slots.size < s.crafting.cells.size := by
        by_cases inBounds : id-Slots.size < s.crafting.cells.size
        · exact inBounds
        · simp [getElem?_neg s.crafting.cells (id-Slots.size) inBounds] at found
      have eq : s.crafting.cells[id-Slots.size] = v := by simpa [getElem?_pos s.crafting.cells (id-Slots.size) h] using found
      let pair := Slots.click s.crafting.held v right
      change Slots.stock s.crafting.slots name wear +
        Slots.stock (s.crafting.cells.set! (id-Slots.size) pair.2) name wear +
        Slots.quantity pair.1 name wear = _
      have ok := update_and_click s.crafting.cells (id-Slots.size) h s.crafting.held right name wear
      rw [eq] at ok
      unfold carriedQuantity
      dsimp only [pair]
      omega
    · rfl

structure CellClick where
  id : Nat
  right : Bool

def replayClicks (s : Session) (clicks : List CellClick) : Session :=
  clicks.foldl (fun state click => clickCell state click.id click.right) s

theorem clickCell_layout (s : Session) (ready : s.crafting.slots.size = Slots.size)
    (id : Nat) (right : Bool) :
    (clickCell s id right).crafting.slots.size = Slots.size ∧
    (clickCell s id right).crafting.cells.size = s.crafting.cells.size := by
  have original : layout s = s.crafting := by simp [layout,ready]
  unfold clickCell
  simp only [original, Id.run, pure]
  split
  · exact ⟨ready,rfl⟩
  split
  · change (s.crafting.slots.set! id _).size = Slots.size ∧ _ = _
    exact ⟨by simp [Array.set!_eq_setIfInBounds,ready],rfl⟩
  split
  · exact ⟨ready,rfl⟩
  split
  · change _ = Slots.size ∧ (s.crafting.cells.set! (id-Slots.size) _).size = _
    exact ⟨ready,by simp [Array.set!_eq_setIfInBounds]⟩
  · exact ⟨ready,rfl⟩

theorem replayClicks_conserves (s : Session) (ready : s.crafting.slots.size = Slots.size)
    (clicks : List CellClick) (name : String) (wear : Nat) :
    let final := replayClicks s clicks
    final.crafting.slots.size = Slots.size ∧ final.crafting.cells.size = s.crafting.cells.size ∧
      carriedQuantity final.crafting name wear = carriedQuantity s.crafting name wear := by
  induction clicks generalizing s with
  | nil => exact ⟨ready,rfl,rfl⟩
  | cons click clicks ih =>
    let next := clickCell s click.id click.right
    have step := clickCell_layout s ready click.id click.right
    have tail := ih next step.1
    exact ⟨tail.1,tail.2.1.trans step.2,
      tail.2.2.trans (clickCell_conserves s ready click.id click.right name wear)⟩

theorem stowHeld_conserves (s : Session) (ready : s.crafting.slots.size = Slots.size)
    (name : String) (wear : Nat) :
    let (next,drop) := stowHeld s
    carriedQuantity next.crafting name wear + Slots.quantity drop name wear =
      carriedQuantity s.crafting name wear := by
  have original : layout s = s.crafting := by simp [layout,ready]
  unfold stowHeld
  simp only [original]
  split
  · simp [Slots.quantity]
  · let moved := Slots.insert s.crafting.slots s.crafting.held
    change Slots.stock moved.1 name wear + Slots.stock s.crafting.cells name wear +
      Slots.quantity ({} : Stack) name wear + Slots.quantity moved.2 name wear = _
    have balance := Slots.insert_conserves s.crafting.slots s.crafting.held name wear
    change Slots.stock moved.1 name wear + Slots.quantity moved.2 name wear = _ at balance
    unfold carriedQuantity
    have empty : Slots.quantity ({} : Stack) name wear = 0 := by simp [Slots.quantity]
    omega

theorem shiftResult_refused (s : Session) (r : Result) (message : String)
    (denied : takeRecipe s r false true = .error message) :
    shiftResult s r = {s with message} := by
  rw [shiftResult,denied]

theorem shiftResult_atomic (s : Session) (r : Result) (recipe : preview s = some r)
    (full : 0 < (Slots.insertPack (layout s).slots r.output true).2.count) :
    (collect s false true).crafting = s.crafting ∧ (collect s false true).game = s.game := by
  by_cases dead : s.health == 0
  · simp [collect,dead]
  · simp only [collect,dead,recipe,Bool.not_false,Bool.and_self,ite_true,Bool.false_eq_true,ite_false]
    have denied : takeRecipe s r false true = .error "Inventory full." := by
      simp [takeRecipe,List.forIn_cons,full]
      rfl
    rw [shiftResult_refused s r _ denied]
    exact ⟨rfl,rfl⟩

theorem shiftResult_stops (s next : Session) (r refreshed : Result)
    (taken : takeRecipe s r false true = .ok next) (again : preview next = some refreshed)
    (size : r.output.count ≤ refreshed.output.count) : shiftResult s r = next := by
  rw [shiftResult, taken]
  simp [again,Nat.not_lt.mpr size]

theorem shiftResult_revisits (s next : Session) (r refreshed : Result)
    (taken : takeRecipe s r false true = .ok next) (again : preview next = some refreshed)
    (size : refreshed.output.count < r.output.count) :
    shiftResult s r = shiftResult next refreshed := by
  rw [shiftResult, taken]
  simp [again,size]

theorem quickGrid_conserves (s : Session) (ready : s.crafting.slots.size = Slots.size)
    (i : Nat) (name : String) (wear : Nat) :
    carriedQuantity (quickGrid s i).crafting name wear = carriedQuantity s.crafting name wear := by
  have layoutEq : layout s = s.crafting := by simp [layout,ready]
  unfold quickGrid
  simp only [layoutEq,Id.run,pure]
  split
  · rfl
  split
  · rename_i cell found
    split
    · rfl
    · obtain ⟨h,cellEq⟩ := Array.getElem?_eq_some_iff.mp found
      let pair := Slots.insertPack s.crafting.slots cell false
      change Slots.stock pair.1 name wear + Slots.stock (s.crafting.cells.set! i pair.2) name wear +
        Slots.quantity s.crafting.held name wear = _
      have update := Slots.stock_set s.crafting.cells i h pair.2 name wear
      have accounted := Slots.insertPack_conserves s.crafting.slots cell false name wear
      change Slots.stock pair.1 name wear + Slots.quantity pair.2 name wear = _ at accounted
      simp only [Array.set!_eq_setIfInBounds,Array.setIfInBounds,h,dite_true,carriedQuantity]
      rw [cellEq] at update
      omega
  · rfl

theorem throwCursor_conserves (s : Session) (right : Bool) (name : String) (wear : Nat) :
    carriedQuantity (throwCursor s right).crafting name wear +
        Drops.quantityOf (throwCursor s right).drops name wear =
      carriedQuantity s.crafting name wear + Drops.quantityOf s.drops name wear := by
  unfold throwCursor
  dsimp only
  split
  · rfl
  · rename_i active
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at active
    have valid : s.crafting.held.name.isEmpty = false := Bool.eq_false_iff.mpr active.2
    simp only [carriedQuantity]
    let n := if right then 1 else s.crafting.held.count
    let thrown : Stack := {s.crafting.held with count := n}
    have balance := Drops.toss_quantityOf s.drops (s.body.getD (Physics.spawn s.player))
      s.yaw s.pitch s.worldTime thrown valid name wear
    dsimp [thrown, n] at balance
    rw [balance]
    rw [Slots.quantity_withCount]
    simp only [Slots.quantity,Bool.and_eq_true,beq_iff_eq]
    by_cases same : s.crafting.held.name = name ∧ s.crafting.held.wear = wear
    · simp only [same]
      cases right <;> simp <;> omega
    · simp [same]

theorem clickArmour_conserves (s : Session) (ready : s.crafting.slots.size = Slots.size)
    (four : s.armour.size = 4) (i : Nat) (right shift : Bool) (name : String) (wear : Nat) :
    let total := fun (t : Session) => Slots.stock t.crafting.slots name wear +
      Slots.quantity t.crafting.held name wear + Slots.stock t.armour name wear
    total (clickArmour s i right shift) = total s := by
  have original : layout s = s.crafting := by simp [layout,ready]
  dsimp only
  unfold clickArmour
  simp only [Id.run,pure,original]
  split
  · rfl
  · rename_i inRange
    have h : i < s.armour.size := by omega
    simp only [getElem?_pos s.armour i h,Option.getD_some]
    split
    · let pair := Slots.insert s.crafting.slots s.armour[i]
      change Slots.stock pair.1 name wear + Slots.quantity s.crafting.held name wear +
        Slots.stock (s.armour.set! i pair.2) name wear = _
      have stock := Slots.stock_set s.armour i h pair.2 name wear
      have balance := Slots.insert_conserves s.crafting.slots s.armour[i] name wear
      change Slots.stock pair.1 name wear + Slots.quantity pair.2 name wear = _ at balance
      simp only [Array.set!_eq_setIfInBounds,Array.setIfInBounds,h,dite_true]
      omega
    · split
      · rfl
      · let pair := Slots.click s.crafting.held s.armour[i] right
        change Slots.stock s.crafting.slots name wear + Slots.quantity pair.1 name wear +
          Slots.stock (s.armour.set! i pair.2) name wear = _
        have balance := update_and_click s.armour i h s.crafting.held right name wear
        change Slots.stock (s.armour.set! i pair.2) name wear + Slots.quantity pair.1 name wear = _ at balance
        omega

end Voxel.Workbench
