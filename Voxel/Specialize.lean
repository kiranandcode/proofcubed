import Voxel.Analysis

namespace Voxel

def Rule.specialize : Rule → Block → Bounds → Rule
  | .actions steps, _, _ => .actions steps
  | .seq first next, b, i =>
    .seq (first.specialize b i) (next.specialize b (first.infer b i))
  | .ifStock material n yes no, b, i =>
    if b = material then
      if n ≤ i.lo then yes.specialize b i
      else if i.hi < n then no.specialize b i
      else .ifStock material n (yes.specialize b ⟨n, i.hi⟩) (no.specialize b ⟨i.lo, n - 1⟩)
    else .ifStock material n (yes.specialize b i) (no.specialize b i)

theorem Rule.exec_specialize (r : Rule) (b : Block) (i : Bounds) (s : Game)
    (h : i.Contains (s.inventory.count b)) :
    (r.specialize b i).exec s = r.exec s := by
  induction r generalizing i s with
  | actions steps => rfl
  | seq first next ihFirst ihNext =>
    simp only [Rule.specialize, Rule.exec, ihFirst i s h]
    exact ihNext _ _ (first.infer_sound b i s h)
  | ifStock material n yes no ihYes ihNo =>
    by_cases same : b = material
    · subst material
      simp only [Rule.specialize, Rule.exec, ↓reduceIte]
      by_cases enough : n ≤ i.lo
      · have guard := Nat.le_trans enough h.1
        simpa only [ite_eq_left enough, ite_eq_left guard] using ihYes i s h
      · by_cases tooFew : i.hi < n
        · have guard : ¬n ≤ s.inventory.count b := by have := h.2; omega
          simpa only [ite_eq_right enough, ite_eq_left tooFew, ite_eq_right guard] using ihNo i s h
        · simp only [ite_eq_right enough, ite_eq_right tooFew, Rule.exec]
          by_cases guard : n ≤ s.inventory.count b
          · simpa only [ite_eq_left guard] using ihYes ⟨n, i.hi⟩ s ⟨guard, h.2⟩
          · have upper : s.inventory.count b ≤ n - 1 := by omega
            simpa only [ite_eq_right guard] using ihNo ⟨i.lo, n - 1⟩ s ⟨h.1, upper⟩
    · simp only [Rule.specialize, ite_eq_right same, Rule.exec]
      split
      · exact ihYes i s h
      · exact ihNo i s h

example : (Rule.seq (.actions [.craft]) (.ifStock .wood 3 (.actions [.craft]) (.actions []))).specialize
    .wood ⟨2, 3⟩ = .seq (.actions [.craft]) (.actions []) := rfl

example : (Rule.ifStock .wood 2 craftPair (.actions [])).specialize .wood ⟨0, 3⟩ =
    .ifStock .wood 2 (.actions [.craft, .craft]) (.actions []) := rfl

end Voxel
