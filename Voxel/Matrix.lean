import Std

namespace Voxel

inductive Axis where
  | x | y | z
  deriving DecidableEq

def Axis.ofFin : Fin 3 → Axis
  | ⟨0, _⟩ => .x
  | ⟨1, _⟩ => .y
  | ⟨2, _⟩ => .z

abbrev Matrix (row col : Type) := row → col → Int

namespace Matrix

def mul {n : Nat} (a : Matrix r (Fin n)) (b : Matrix (Fin n) c) : Matrix r c :=
  fun i j => Fin.foldl n (fun acc k => acc + a i k * b k j) 0

private theorem accumulate_terms {n : Nat} (term : Fin n → Int) (acc : Int) :
    Fin.foldl n (fun x k => x + term k) acc = acc + (List.ofFn term).sum := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ, List.ofFn_succ, List.sum_cons]
    rw [ih (fun k => term k.succ)]
    exact Int.add_assoc ..

theorem mul_apply {n : Nat} (a : Matrix r (Fin n)) (b : Matrix (Fin n) c) (i : r) (j : c) :
    mul a b i j = (List.ofFn (fun k => a i k * b k j)).sum := by
  simpa [mul] using accumulate_terms (fun k => a i k * b k j) 0

@[inline] def mul3 (a : Matrix r Axis) (b : Matrix Axis c) : Matrix r c :=
  fun i j => a i .x * b .x j + a i .y * b .y j + a i .z * b .z j

theorem mul3_eq_mul (a : Matrix r Axis) (b : Matrix Axis c) :
    mul3 a b = mul (fun i k => a i (Axis.ofFin k)) (fun k j => b (Axis.ofFin k) j) := by
  funext i j
  change _ = 0 + a i .x * b .x j + a i .y * b .y j + a i .z * b .z j
  simp [mul3]

def identity : Matrix Axis Axis := fun i j => if i = j then 1 else 0

theorem identity_mul3 (m : Matrix Axis c) : mul3 identity m = m := by
  funext i j
  cases i <;> simp [mul3, identity]

theorem mul3_identity (m : Matrix r Axis) : mul3 m identity = m := by
  funext i j
  cases j <;> simp [mul3, identity]

end Matrix
end Voxel
