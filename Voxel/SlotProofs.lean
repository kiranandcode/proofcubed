import Voxel.Workbench
import Voxel.Drops

namespace Voxel.Slots
open Crafting

def stock (cells : Array Stack) (name : String) (wear : Nat) : Nat :=
  (cells.toList.map (fun s => quantity s name wear)).sum

theorem stock_set (xs : Array Stack) (i : Nat) (h : i < xs.size) (v : Stack)
    (name : String) (wear : Nat) :
    stock (xs.set i v h) name wear + quantity xs[i] name wear =
    stock xs name wear + quantity v name wear := by
  obtain ⟨ys⟩ := xs
  simp only [stock,Array.toList_set]
  induction ys generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have hi : i < ys.length := by simpa using h
      have prev := ih i hi
      simp [List.set] at prev ⊢
      omega

private def Remainder (left src : Stack) : Prop :=
  left.count ≤ src.count ∧ (left.count = 0 ∨ left.name = src.name ∧ left.wear = src.wear)

private theorem remainder_refl (s : Stack) : Remainder s s := ⟨Nat.le_refl _, Or.inr ⟨rfl,rfl⟩⟩

private theorem remainder_trans {a b c : Stack} (ab : Remainder a b) (bc : Remainder b c) : Remainder a c := by
  obtain ⟨hab,ea⟩ := ab; obtain ⟨hbc,eb⟩ := bc
  refine ⟨Nat.le_trans hab hbc, ?_⟩
  rcases ea with h | ⟨h,k⟩
  · exact Or.inl h
  · rcases eb with h' | ⟨u,v⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h.trans u,k.trans v⟩

private theorem transfer_remainder (src dst : Stack) (n : Nat) :
    Remainder (transfer src dst n).1 src := by
  unfold transfer
  split
  · exact remainder_refl _
  dsimp only; split
  · exact remainder_refl _
  · simp only [withCount]
    split <;> simp_all [Remainder]

private theorem pass_spec (emptyPass : Bool) (fuel i : Nat) (xs : Array Stack) (src : Stack)
    (name : String) (wear : Nat) :
    let (ys,left) := insertPass emptyPass fuel i xs src
    ys.size = xs.size ∧ Remainder left src ∧ stock ys name wear + quantity left name wear =
      stock xs name wear + quantity src name wear := by
  induction fuel generalizing i xs src with
  | zero => exact ⟨rfl,remainder_refl _,rfl⟩
  | succ fuel ih =>
    simp only [insertPass]
    split
    · exact ⟨rfl,remainder_refl _,rfl⟩
    split
    case isFalse => exact ⟨rfl,remainder_refl _,rfl⟩
    rename_i h
    split
    case isFalse => exact ih _ _ _
    split
    case isFalse => exact ih _ _ _
    let pair := transfer src xs[i] src.count
    obtain ⟨sz,remaining,qty⟩ := ih (i+1) (xs.set i pair.2 h) pair.1
    refine ⟨sz.trans (by simp),remainder_trans remaining (transfer_remainder ..),?_⟩
    have changed := stock_set xs i h pair.2 name wear
    have moved := transfer_conserves src xs[i] src.count name wear
    change quantity pair.1 name wear + quantity pair.2 name wear = _ at moved
    rw [qty]
    omega

private theorem insert_spec (xs : Array Stack) (src : Stack) (name : String) (wear : Nat) :
    let (ys,left) := insert xs src
    ys.size = xs.size ∧ Remainder left src ∧ stock ys name wear + quantity left name wear =
      stock xs name wear + quantity src name wear := by
  let first := insertPass false xs.size 0 xs src
  have a := pass_spec false xs.size 0 xs src name wear
  change first.1.size = _ ∧ Remainder first.2 src ∧ _ at a
  have b := pass_spec true first.1.size 0 first.1 first.2 name wear
  exact ⟨b.1.trans a.1, remainder_trans b.2.1 a.2.1, b.2.2.trans a.2.2⟩

theorem insert_conserves (xs : Array Stack) (src : Stack) (name : String) (wear : Nat) :
    let (ys,left) := insert xs src
    stock ys name wear + quantity left name wear = stock xs name wear + quantity src name wear :=
  (insert_spec xs src name wear).2.2

theorem insert_size (xs : Array Stack) (src : Stack) : (insert xs src).1.size = xs.size :=
  (insert_spec xs src src.name src.wear).1

theorem insert_remainder (xs : Array Stack) (src : Stack) :
    let left := (insert xs src).2
    left.count ≤ src.count ∧ (left.count = 0 ∨ left.name = src.name ∧ left.wear = src.wear) :=
  (insert_spec xs src src.name src.wear).2.1

private theorem orderedPass_spec (emptyPass : Bool) (xs : Array Stack) (src : Stack)
    (order : List Nat) (name : String) (wear : Nat) :
    (insertOrderedPass emptyPass xs src order).1.size = xs.size ∧
    stock (insertOrderedPass emptyPass xs src order).1 name wear +
      quantity (insertOrderedPass emptyPass xs src order).2 name wear =
      stock xs name wear + quantity src name wear := by
  induction order generalizing xs src with
  | nil => exact ⟨rfl,rfl⟩
  | cons i rest ih =>
    simp only [insertOrderedPass]
    split
    · exact ⟨rfl,rfl⟩
    split
    case isFalse => exact ih _ _
    rename_i h
    split
    case isFalse => exact ih _ _
    let pair := transfer src xs[i] src.count
    have next := ih (xs.set i pair.2 h) pair.1
    have edit := stock_set xs i h pair.2 name wear
    have moved := transfer_conserves src xs[i] src.count name wear
    change quantity pair.1 name wear + quantity pair.2 name wear = _ at moved
    exact ⟨next.1.trans (by simp), by rw [next.2]; omega⟩

theorem insertPack_conserves (slots : Array Stack) (incoming : Stack) (reverse : Bool)
    (name : String) (wear : Nat) :
    let (ys,left) := insertPack slots incoming reverse
    stock ys name wear + quantity left name wear = stock slots name wear + quantity incoming name wear := by
  unfold insertPack
  exact (orderedPass_spec true _ _ _ name wear).2.trans (orderedPass_spec false _ _ _ name wear).2

theorem insertPack_size (slots : Array Stack) (incoming : Stack) (reverse : Bool) :
    (insertPack slots incoming reverse).1.size = slots.size := by
  unfold insertPack
  exact (orderedPass_spec true _ _ _ "" 0).1.trans (orderedPass_spec false _ _ _ "" 0).1

end Voxel.Slots

namespace Voxel.Workbench
open Crafting

private theorem incomingUnits (left src : Stack) (h : left.count ≤ src.count)
    (id : left.count = 0 ∨ left.name = src.name ∧ left.wear = src.wear)
    (name : String) (wear : Nat) :
    Slots.quantity src name wear = Slots.quantity left name wear +
      (if src.name = name ∧ src.wear = wear then src.count-left.count else 0) := by
  rcases id with empty | ⟨sameName,sameWear⟩
  · simp [Slots.quantity, empty]
  · simp only [Slots.quantity,sameName,sameWear]
    split <;> omega

theorem pickup_committed_stock (s : Session) (v : Stack) (name : String) (wear : Nat)
    (ok : 0 < (pickup s v).2) :
    Slots.stock (pickup s v).1.crafting.slots name wear = Slots.stock (items s) name wear +
      (if v.name = name ∧ v.wear = wear then (pickup s v).2 else 0) := by
  obtain ⟨accounted,award⟩ := pickup_slots s v ok
  obtain ⟨h,id⟩ := Slots.insert_remainder (items s) v
  have actual := Slots.insert_conserves (items s) v name wear
  have incoming := incomingUnits _ v h id name wear
  rw [accounted,award]
  omega

private theorem items_of_size (s : Session) (ready : s.crafting.slots.size = Slots.size) :
    items s = s.crafting.slots := by simp [items,layout,ready]

private theorem scan_size (xs : List α) (init : Array Stack × β)
    (step : α → Array Stack × β → Id (ForInStep (Array Stack × β)))
    (stable : ∀ x acc, match step x acc with
      | .done p | .yield p => p.1.size = acc.1.size) :
    (forIn xs init step : Id (Array Stack × β)).1.size = init.1.size := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    have ok := stable x init
    cases h : step x init with
    | done p => simpa [h,bind,pure] using ok
    | yield p => simpa [h,bind] using (ih p).trans (by simpa [h] using ok)

private theorem arrayScan_size (xs : Array α) (init : Array Stack × β)
    (step : α → Array Stack × β → Id (ForInStep (Array Stack × β)))
    (stable : ∀ x acc, match step x acc with
      | .done p | .yield p => p.1.size = acc.1.size) :
    (forIn xs init step : Id (Array Stack × β)).1.size = init.1.size := by
  rw [← Array.forIn_toList]
  exact scan_size _ _ _ stable

theorem items_size (s : Session) : (items s).size = Slots.size := by
  unfold items layout
  split
  · rename_i ready
    simpa using ready
  · simp only [Id.run,bind,pure]
    rw [arrayScan_size]
    · rw [scan_size]
      · simp [Slots.blank]
      · intro x a
        split <;> rename_i equation
        all_goals repeat' split at equation
        all_goals cases equation <;> simp [Array.set!]
    · intro x a
      split <;> rename_i equation
      all_goals split at equation <;> cases equation <;> simp [Slots.insert_size]

theorem pickup_stock (s : Session) (v : Stack) (name : String) (wear : Nat) :
    Slots.stock (items (pickup s v).1) name wear = Slots.stock (items s) name wear +
      (if v.name = name ∧ v.wear = wear then (pickup s v).2 else 0) := by
  by_cases zero : (pickup s v).2 = 0
  · have eq := pickup_zero s v (Slots.insert_remainder (items s) v).1 zero
    simp [eq,zero]
  · have ok : 0 < (pickup s v).2 := by omega
    have eq := (pickup_slots s v ok).1
    have sz : (pickup s v).1.crafting.slots.size = Slots.size := by
      rw [eq, Slots.insert_size, items_size]
    rw [items_of_size _ sz]
    exact pickup_committed_stock s v name wear ok

theorem pickup_bound (s : Session) (v : Stack) : (pickup s v).2 ≤ v.count := by
  by_cases ok : 0 < (pickup s v).2
  · rw [(pickup_slots s v ok).2]; omega
  · omega

theorem pickup_conserves_world (w : World) (player : Physics.Body) (drops : Array Drops.Item)
    (s : Session) (name : String) (wear : Nat) :
    let r := Drops.tickReport w player drops s pickup
    Slots.stock (items r.bag) name wear + Drops.quantityOf r.items name wear =
      Slots.stock (items s) name wear + Drops.quantityOf drops name wear := by
  apply Drops.tick_measured w player drops s pickup (fun b => Slots.stock (items b) name wear)
  intro b v
  simpa [Nat.min_eq_left (pickup_bound b v)] using pickup_stock b v name wear

end Voxel.Workbench
