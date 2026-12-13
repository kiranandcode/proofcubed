import Voxel.Railway
import Voxel.TorchItems

namespace Voxel

theorem TorchItems.lift_one (s : Session) (i : Nat) (t : Torches.Torch)
    (target : s.torches[i]? = some t) (alive : s.health ≠ 0) (reachable : s.inReach t.cell = true) :
    (lift s i).torches = s.torches.eraseIdxIfInBounds i ∧
    (lift s i).drops = Drops.spawn s.drops t.cell Torches.item ∧
    Drops.quantity (lift s i).drops = Drops.quantity s.drops + 1 := by
  simp [lift, target, alive, reachable, Drops.spawn_quantity _ _ _ _ (by decide : Torches.item.isEmpty = false)]

theorem Railway.recoverCart_loot (s : Session) (i : Nat) (cart : Rails.Cart)
    (target : s.carts[i]? = some cart) (emptyCart : cart.cargo = none) (unpowered : cart.engine = none) (alive : s.health ≠ 0)
    (onFoot : s.ridingCart = none) (offBoat : s.ridingBoat = none) :
    let next := recoverCart s i
    match VehicleDamage.strike cart.damage (Workbench.hotbarStack s).name with
    | some damage => next.drops = s.drops ∧ next.carts = s.carts.setIfInBounds i {cart with damage}
    | none => next.drops = Drops.spawn s.drops cart.cell Rails.cartItem ∧
              Drops.quantity next.drops = Drops.quantity s.drops + 1 ∧ next.carts = s.carts.eraseIdxIfInBounds i := by
  cases h : VehicleDamage.strike cart.damage (Workbench.hotbarStack s).name <;>
    simp [recoverCart,wreckDrops,emptyCart,unpowered,target,alive,onFoot,offBoat,h,
      Drops.spawn_quantity _ _ _ _ (by decide : Rails.cartItem.isEmpty = false)]

theorem Railway.recoverFurnaceCart_loot (s : Session) (i : Nat) (c : Rails.Cart) (e : FurnaceCart.Engine)
    (target : s.carts[i]? = some c) (cargo : c.cargo = none) (engine : c.engine = some e)
    (alive : s.health ≠ 0) (onFoot : s.ridingCart = none) (offBoat : s.ridingBoat = none)
    (fatal : VehicleDamage.strike c.damage (Workbench.hotbarStack s).name = none) :
    (recoverCart s i).carts = s.carts.eraseIdxIfInBounds i ∧
    Drops.quantity (recoverCart s i).drops = Drops.quantity s.drops + 2 := by
  simp [recoverCart,wreckDrops,target,cargo,engine,alive,onFoot,offBoat,fatal]

theorem Railway.recoverStorageCart_loot (s : Session) (i : Nat) (cart : Rails.Cart) (cells : Array Crafting.Stack)
    (target : s.carts[i]? = some cart) (cargo : cart.cargo = some cells) (alive : s.health ≠ 0)
    (onFoot : s.ridingCart = none) (offBoat : s.ridingBoat = none)
    (fatal : VehicleDamage.strike cart.damage (Workbench.hotbarStack s).name = none) :
    (recoverCart s i).carts = s.carts.eraseIdxIfInBounds i ∧
    Drops.quantity (recoverCart s i).drops = Drops.quantity s.drops + ChestSpill.count cells + 2 := by
  simp [recoverCart,wreckDrops,target,cargo,alive,onFoot,offBoat,fatal,
    CartDrops.spill_quantity,ChestSpill.count]

end Voxel
