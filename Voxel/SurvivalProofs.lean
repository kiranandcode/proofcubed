import Voxel.Survival
import Voxel.WorkbenchProofs
import Voxel.CollisionView

namespace Voxel.Survival

theorem tick_wellFormed (s : Session) (i : Physics.Input) (h : s.WellFormed) :
    (tick s i).WellFormed := by
  unfold tick
  split
  · exact h
  · let pos := standingCell (motion s i).2.player
    have stand : canStand s.game.world (if canStand s.game.world pos then pos else s.player) = true := by
      split
      · assumption
      · exact h.standing
    dsimp only
    split
    · exact ⟨h.addressed, stand, h.slotValid, h.aimMin, h.aimMax⟩
    · split <;> exact ⟨h.addressed, stand, h.slotValid, h.aimMin, h.aimMax⟩

theorem respawn_wellFormed (s : Session) (h : s.WellFormed) : (respawn s).WellFormed := by
  unfold respawn
  split
  · exact h
  · refine ⟨h.addressed, ?_, h.slotValid, h.aimMin, h.aimMax⟩
    dsimp only
    split
    · assumption
    · exact h.standing

theorem movement_save_restore (s : Session) (inputs : List Physics.Input) (h : s.WellFormed) :
    let final := inputs.foldl tick s
    ∃ loaded, final.save.restore = .ok loaded ∧
      ∀ p, loaded.game.world.get p = final.game.world.get p := by
  induction inputs generalizing s with
  | nil => exact h.save_restore
  | cons i rest ih => exact ih _ (tick_wellFormed s i h)

theorem save_restore_body (s loaded : Session) (b : Physics.Body) (h : s.WellFormed)
    (savedBody : s.body = some b) (clear : Physics.canOccupy s.game.world b = true)
    (velocity : b.vy.natAbs ≤ 100000) (restored : s.save.restore = .ok loaded) :
    loaded.body = some b := by
  let w := s.save.edits.foldl (fun world (p,block) => world.set p block) (World.generated s.save.generator)
  have view : CollisionView w s.game.world := fun p => congrArg Block.passable (s.replay_save_get h.addressed p)
  have safe := (view.body b (fun p _ => congrArg (fun v : Block => (v == .soulSand,v.isSnow)) (s.replay_save_get h.addressed p))).trans clear
  have bs : s.save.body = some b := savedBody
  unfold Save.restore at restored
  split at restored
  · cases restored
  · dsimp only at restored
    split at restored
    · cases restored
    · cases restored
      change (s.save.body.bind fun q => if Physics.canOccupy w q && q.vy.natAbs ≤ 100000 then some q else none) = some b
      simp [bs, safe, velocity]

private theorem tossed_stock (items : Array Drops.Item) (s : Session) (v : Crafting.Stack)
    (name : String) (named : name ≠ "") (wear : Nat) :
    Drops.quantityOf (Drops.toss items (body s) s.yaw s.pitch s.worldTime v) name wear =
      Drops.quantityOf items name wear + Slots.quantity v name wear := by
  by_cases empty : v.name = ""
  · simp [Drops.toss,empty,Slots.quantity,Ne.symm named]
  · have valid : v.name.isEmpty = false := by simpa using empty
    simpa [Slots.quantity] using Drops.toss_quantityOf items (body s) s.yaw s.pitch s.worldTime v valid name wear

theorem closeInventory_conserves (s : Session) (_ready : s.crafting.slots.size = Slots.size)
    (name : String) (named : name ≠ "") (wear : Nat) :
    Workbench.carriedQuantity (closeInventory s).crafting name wear +
      Drops.quantityOf (closeInventory s).drops name wear =
    Workbench.carriedQuantity s.crafting name wear + Drops.quantityOf s.drops name wear := by
  let emit := fun (items : Array Drops.Item) (v : Crafting.Stack) =>
    Drops.toss items (body s) s.yaw s.pitch s.worldTime v
  have ledger (xs : List Crafting.Stack) (ds : Array Drops.Item) :
      Drops.quantityOf (xs.foldl emit ds) name wear =
        Drops.quantityOf ds name wear + (xs.map (fun v => Slots.quantity v name wear)).sum := by
    induction xs generalizing ds with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons]
      rw [ih,tossed_stock _ s _ _ named]
      omega
  have balance (xs : Array Crafting.Stack) (ds : Array Drops.Item) :
      Drops.quantityOf (xs.foldl emit ds) name wear =
        Drops.quantityOf ds name wear + Slots.stock xs name wear := by
    simpa only [Array.foldl_toList,Slots.stock] using ledger xs.toList ds
  have blank : Slots.stock Crafting.emptyGrid name wear = 0 := by
    simp [Slots.stock,Crafting.emptyGrid,Slots.quantity,Ne.symm named]
  simp only [closeInventory,Workbench.carriedQuantity,blank]
  change _ + Slots.quantity {} name wear + Drops.quantityOf
    ((#[s.crafting.held] ++ s.crafting.cells).foldl emit s.drops) name wear = _
  rw [balance]
  simp [Slots.quantity,Slots.stock,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Ne.symm named]

theorem closeInventory_keeps_pack (s : Session) :
    (closeInventory s).crafting.slots = s.crafting.slots ∧
    (closeInventory s).crafting.hotbar = s.crafting.hotbar := ⟨rfl,rfl⟩

end Voxel.Survival
