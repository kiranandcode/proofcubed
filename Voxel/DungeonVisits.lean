import Std

namespace Voxel

structure DungeonVisits where
  order : Array (Int × Int)
  private keys : Std.HashSet (Int × Int)
  private agrees : ∀ p, p ∈ keys ↔ p ∈ order

namespace DungeonVisits

def restore (order : Array (Int × Int)) : DungeonVisits :=
  ⟨order, .ofList order.toList, by simp⟩

def reserve? (v : DungeonVisits) (p : Int × Int) : Option DungeonVisits :=
  if p ∈ v.keys then none
  else some ⟨v.order.push p, v.keys.insert p, by
    intro q
    simp only [Std.HashSet.mem_insert, beq_iff_eq, v.agrees, Array.mem_push]
    exact ⟨fun h => h.elim (fun eq => .inr eq.symm) Or.inl,
           fun h => h.elim Or.inr (fun eq => .inl eq.symm)⟩⟩

theorem reserved_iff (v : DungeonVisits) (p : Int × Int) :
    (v.reserve? p).isNone = true ↔ p ∈ v.order := by
  unfold reserve?
  split <;> simp_all [v.agrees]

theorem reserve_order {v next : DungeonVisits} {p : Int × Int}
    (fresh : v.reserve? p = some next) : next.order = v.order.push p := by
  unfold reserve? at fresh
  split at fresh
  · contradiction
  · injection fresh with eq
    subst next
    rfl

end DungeonVisits
end Voxel
