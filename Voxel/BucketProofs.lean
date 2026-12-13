import Voxel.Buckets
import Voxel.CollisionView

namespace Voxel.Buckets
open Crafting

private theorem allowed (k : Use) (b : Block) (h : k.accepts b = true) : k.block.passable = b.passable := by
  cases k <;> cases b <;> first | rfl | exact h.symm | contradiction

theorem frame (s : Session) (p q : Pos) (k : Use) (other : p ≠ q) :
    (useAt s p k).game.world.get q = s.game.world.get q := by
  unfold useAt
  dsimp only [Id.run,pure]
  split
  · rfl
  · split
    · split
      · rfl
      · exact World.get_set_of_ne _ _ _ _ other
    · rfl

theorem passability (s : Session) (p : Pos) (k : Use) : CollisionView (useAt s p k).game.world s.game.world := by
  unfold useAt
  dsimp only [Id.run,pure]
  split
  · exact fun _ => rfl
  · rename_i valid
    split
    · split
      · exact fun _ => rfl
      · apply CollisionView.write
        apply allowed
        simpa using (show k.accepts (s.game.world.get p) = true by simp_all)
    · exact fun _ => rfl

theorem collision (s : Session) (p : Pos) (k : Use) (body : Physics.Body) :
    Physics.canOccupy (useAt s p k).game.world body = Physics.canOccupy s.game.world body :=
  by
    unfold useAt
    dsimp only [Id.run,pure]
    split
    · rfl
    · rename_i valid
      split
      · split
        · rfl
        · have accept : k.accepts (s.game.world.get p) = true := by simp_all
          apply CollisionView.write_body _ _ _ (allowed _ _ accept)
          intro blocked
          generalize h : s.game.world.get p = b at *
          cases k <;> cases b <;> first | rfl | contradiction
      · rfl

theorem exchange (s : Session) (p : Pos) (k : Use) (name : String) (wear : Nat)
    (changed : (useAt s p k).waterRevision ≠ s.waterRevision) :
    Slots.stock (useAt s p k).crafting.slots name wear + Slots.quantity (Stack.of k.input 1) name wear =
      Slots.stock (Workbench.items s) name wear + Slots.quantity (Stack.of k.output 1) name wear := by
  unfold useAt at *
  dsimp only [Id.run,pure] at *
  split at changed
  · contradiction
  · rename_i allowed
    split at changed
    · rename_i idx
      split at changed
      · contradiction
      · rename_i source
        have atSlot : (Workbench.layout s).slots[(Workbench.layout s).hotbar] = Stack.of k.input 1 := by simpa using source
        simp only [allowed,↓reduceIte,idx,source]
        have count := Slots.stock_set (Workbench.layout s).slots (Workbench.layout s).hotbar idx (Stack.of k.output 1) name wear
        rw [atSlot] at count
        exact count
    · contradiction

end Voxel.Buckets
