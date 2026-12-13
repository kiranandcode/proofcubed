import Voxel.CartMotion

namespace Voxel.CartFluid
open Rails VehicleDamage

def burning (w : World) (m : CartKinematics) : Bool :=
  (CartMotion.bounds m).cells.any (fun p => (w.get p).isLava)

def damage (d : Counter) (hot : Bool) : Option Counter :=
  let n := d.val-1 + if hot then 10 else 0
  if h : n < 41 then some ⟨n,h⟩ else none

theorem wet_does_not_damage (d : Counter) :
    (damage d false).map Fin.val = some (d.val-1) := by
  have bounded := d.isLt
  simp [damage, show d.val-1 < 41 by omega]

theorem lava_destroys_iff (d : Counter) : damage d true = none ↔ 31 < d.val := by
  simp [damage]
  omega

def contact (d : Counter) (w : World) (m : CartKinematics) :=
  damage d (burning w m)

theorem no_lava_preserves_cart (d : Counter) (w : World) (m : CartKinematics)
    (clear : ∀ p, (w.get p).isLava = false) :
    (contact d w m).map Fin.val = some (d.val-1) := by
  have dry : burning w m = false := by simp [burning,clear]
  simpa [contact,dry] using wet_does_not_damage d

theorem five_lava_contacts_break_every_cart : ∀ d : Counter,
    (List.replicate 5 true).foldl (fun cart hot => cart.bind (fun n => damage n hot)) (some d) = none := by decide

end Voxel.CartFluid
