import Voxel.Rules

namespace Voxel

structure Bounds where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def Bounds.exact (n : Nat) : Bounds := ⟨n, n⟩

def Bounds.Contains (i : Bounds) (n : Nat) : Prop := i.lo ≤ n ∧ n ≤ i.hi

private def materialTransfer (b : Block) (i : Bounds) : Action → Bounds
  | .mine _ => ⟨i.lo, i.hi + 1⟩
  | .place _ material => if b = material then ⟨i.lo - 1, i.hi⟩ else i
  | .craft =>
    match b with
    | .wood => ⟨i.lo - 1, i.hi - 1⟩
    | .planks => ⟨i.lo, i.hi + 4⟩
    | _ => i

def transfer (b : Block) (i : Bounds) (a : Action) : Bounds :=
  if b.isLiquid then .exact 0 else materialTransfer b i a

@[simp] theorem liquid_transfer (b : Block) (wet : b.isLiquid = true) (i : Bounds) (a : Action) :
    transfer b i a = .exact 0 := by simp [transfer,wet]

def analyze (b : Block) (start : Bounds) : List Action → Bounds
  | [] => start
  | a :: rest => analyze b (transfer b start a) rest

theorem transfer_sound (s : Game) (b : Block) (i : Bounds) (a : Action)
    (h : i.Contains (s.inventory.count b)) :
    (transfer b i a).Contains ((step s a).inventory.count b) := by
  by_cases wet : b.isLiquid = true
  · simp [transfer,wet,Bounds.exact,Bounds.Contains,Inventory.liquid_count _ _ wet]
  simp only [transfer,wet]
  cases a with
  | mine p =>
    by_cases good : portable (s.world.get p).minedBlock = true
    · have dry := portable_dry _ good
      have till := portable_not_farmland _ good
      by_cases same : b = (s.world.get p).minedBlock
      · subst b
        by_cases cage : (s.world.get p).minedBlock.isSpawner = true <;>
          by_cases ice : (s.world.get p).minedBlock == .ice <;>
          simp [materialTransfer, step, good, dry,till,cage,ice, Bounds.Contains] at * <;> omega
      · simp [materialTransfer, step, good, same, dry,till, Bounds.Contains] at * <;> omega
    · simp [materialTransfer, step, good, Bounds.Contains] at * <;> omega
  | place p material =>
    by_cases good : (portable material && ((s.world.get p).passable || (s.world.get p).isSnow) && s.inventory material > 0) = true
    · have allowed : portable material = true := by
        have parts := good
        simp only [Bool.and_eq_true] at parts
        exact parts.1.1
      have dry := portable_dry _ allowed
      have till := portable_not_farmland _ allowed
      by_cases same : b = material
      · subst b
        simp [materialTransfer, step, good, dry,till, Bounds.Contains] at * <;> omega
      · simp [materialTransfer, step, good, same, dry,till, Bounds.Contains] at * <;> omega
    · by_cases same : b = material <;>
        simp [materialTransfer, step, good, same, Bounds.Contains] at * <;> omega
  | craft =>
    by_cases good : s.inventory.wood > 0 <;> cases b <;>
      simp [materialTransfer, step, good, Bounds.Contains, Inventory.count] at h ⊢ <;> omega

theorem analyze_sound (s : Game) (b : Block) (i : Bounds) (as : List Action)
    (h : i.Contains (s.inventory.count b)) :
    (analyze b i as).Contains ((run s as).inventory.count b) := by
  induction as generalizing s i with
  | nil => exact h
  | cons a as ih =>
    exact ih (step s a) (transfer b i a) (transfer_sound s b i a h)

theorem place_after_empty_bound (s : Game) (b : Block) (i : Bounds)
    (as : List Action) (p : Pos) (h : i.Contains (s.inventory.count b))
    (empty : (analyze b i as).hi = 0) :
    step (run s as) (.place p b) = run s as := by
  apply place_empty_stack
  have upper := (analyze_sound s b i as h).2
  change (run s as).inventory.count b = 0
  omega

inductive Rule
  | actions (steps : List Action)
  | seq (first next : Rule)
  | ifStock (material : Block) (quantity : Nat) (yes no : Rule)
  deriving Repr

def Rule.exec : Rule → Game → Game
  | .actions steps, s => run s steps
  | .seq first next, s => next.exec (first.exec s)
  | .ifStock material n yes no, s =>
    if n ≤ s.inventory.count material then yes.exec s else no.exec s

def Bounds.join (left right : Bounds) : Bounds := ⟨min left.lo right.lo, max left.hi right.hi⟩

theorem Bounds.join_left {l r : Bounds} {n : Nat} (h : l.Contains n) :
    (l.join r).Contains n := by
  exact ⟨Nat.le_trans (Nat.min_le_left _ _) h.1, Nat.le_trans h.2 (Nat.le_max_left _ _)⟩

theorem Bounds.join_right {l r : Bounds} {n : Nat} (h : r.Contains n) :
    (l.join r).Contains n := by
  exact ⟨Nat.le_trans (Nat.min_le_right _ _) h.1, Nat.le_trans h.2 (Nat.le_max_right _ _)⟩

def Rule.infer : Rule → Block → Bounds → Bounds
  | .actions steps, b, i => analyze b i steps
  | .seq first next, b, i => next.infer b (first.infer b i)
  | .ifStock material n yes no, b, i =>
    if b = material then
      if n ≤ i.lo then yes.infer b i
      else if i.hi < n then no.infer b i
      else (yes.infer b ⟨n, i.hi⟩).join (no.infer b ⟨i.lo, n - 1⟩)
    else (yes.infer b i).join (no.infer b i)

theorem Rule.infer_sound (r : Rule) (b : Block) (i : Bounds) (s : Game)
    (h : i.Contains (s.inventory.count b)) :
    (r.infer b i).Contains ((r.exec s).inventory.count b) := by
  induction r generalizing i s with
  | actions steps => exact analyze_sound s b i steps h
  | seq first next ihFirst ihNext => exact ihNext _ _ (ihFirst _ _ h)
  | ifStock material n yes no ihYes ihNo =>
    by_cases same : b = material
    · subst material
      simp only [Rule.infer, Rule.exec, ↓reduceIte]
      by_cases enough : n ≤ i.lo
      · have guard := Nat.le_trans enough h.1
        simpa only [ite_eq_left enough, ite_eq_left guard] using ihYes i s h
      · by_cases tooFew : i.hi < n
        · have guard : ¬n ≤ s.inventory.count b := by have := h.2; omega
          simpa only [ite_eq_right enough, ite_eq_left tooFew, ite_eq_right guard] using ihNo i s h
        · simp only [ite_eq_right enough, ite_eq_right tooFew]
          by_cases guard : n ≤ s.inventory.count b
          · rw [ite_eq_left guard]
            exact Bounds.join_left (ihYes _ _ ⟨guard, h.2⟩)
          · rw [ite_eq_right guard]
            apply Bounds.join_right
            apply ihNo
            exact ⟨h.1, by change s.inventory.count b ≤ n - 1; omega⟩
    · simp only [Rule.infer, Rule.exec, ite_eq_right same]
      split
      · exact Bounds.join_left (ihYes _ _ h)
      · exact Bounds.join_right (ihNo _ _ h)

def craftPair : Rule := .ifStock .wood 2 (.actions [.craft, .craft]) (.actions [])

example : craftPair.infer .wood ⟨1, 3⟩ = ⟨0, 1⟩ := by decide

end Voxel
