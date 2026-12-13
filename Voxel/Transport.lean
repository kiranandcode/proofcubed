import Voxel.SpiderPlay
import Voxel.Ranged
import Voxel.TorchItems
import Voxel.Cows
import Voxel.Boating
import Voxel.Railway

namespace Voxel.Transport

inductive Target where
  | boat (index : Nat)
  | cart (index : Nat)
  | rail (cell : Pos)
  | torch (index : Nat)
  | creature
  | resident (index : Nat)
  | spider
  | skeleton
  | pig
  | cow
  | sheep
  deriving Repr, BEq

private def nearer (a b : Option (Target × Rat)) : Option (Target × Rat) :=
  match a,b with
  | some h,some k => if h.2 ≤ k.2 then a else b
  | _,none => a
  | none,_ => b

def target (s : Session) (yaw pitch : Int) (punch : Bool) : Option Target := Id.run do
  let eye := (Survival.body s).eye
  let mut best : Option (Target × Rat) := none
  if s.ridingBoat.isNone && s.ridingCart.isNone then
    best := (Boating.aimed s yaw pitch).map fun (i,d) => (.boat i,4000*d)
    best := nearer best ((Railway.aimed s yaw pitch).map fun (i,d) => (.cart i,4000*d))
    if punch && !s.rails.cells.isEmpty then
      if let some (p,d) := Railway.aimedRailHit s yaw pitch then
        best := nearer best (some (.rail p,(Sight.blockReachMm : Rat)*d))
  if punch || (Workbench.hotbarStack s).name == Buckets.empty then
    if let some cow := s.cows.animal then
      best := nearer best ((Cows.hit s.game.world eye yaw pitch cow).map fun d => (.cow,3000*d))
  if punch || (Workbench.hotbarStack s).name == "overworld:shears" then
    if let some a := s.sheep.animal then
      best := nearer best ((Sheep.hit s.game.world eye yaw pitch a).map fun d => (.sheep,3000*d))
  if punch then
    for i in [:s.residents.size] do
      let mob := s.residents[i]!.mob
      best := nearer best ((mob.hits s.game.world eye yaw pitch).map fun d => (.resident i,3000*d))
    best := nearer best ((Ranged.aimed s yaw pitch).map fun d => (.skeleton,3000*d))
    best := nearer best ((TorchItems.aimed s yaw pitch).map fun (i,d) => (.torch i,(Sight.blockReachMm : Rat)*d))
    if let some pig := s.pigs.pig then
      best := nearer best ((Pigs.hit s.game.world eye yaw pitch pig).map fun d => (.pig,3000*d))
    if let some m := s.spider then
      best := nearer best ((Spider.hit s.game.world eye yaw pitch m).map fun d => (.spider,3000*d))
    if let some mob := s.creatures.mob then
      best := nearer best ((Creatures.hitDistance s.game.world eye yaw pitch mob).map fun d => (.creature,3000*d))
  return best.map Prod.fst

def useAim (s : Session) (yaw pitch : Int) : Option Session :=
  if s.ridingBoat.isSome then some (Boating.dismount s)
  else if s.ridingCart.isSome then some (Railway.dismount s)
  else match target s yaw pitch false with
    | some .cow => Cows.milk s yaw pitch
    | some .sheep => Sheep.shear s yaw pitch
    | some (.boat _) => some (Boating.useAim s yaw pitch)
    | some (.cart _) => some (Railway.useAim s yaw pitch)
    | _ => if Boating.selected s then some (Boating.useAim s yaw pitch)
           else if Railway.selected s then some (Railway.useAim s yaw pitch) else none

def punch (s : Session) (hit : Target) (yaw pitch : Int) : Session :=
  match hit with
  | .boat i => Boating.punch s i
  | .cart i => Railway.recoverCart s i
  | .rail p => Railway.recoverRail s p
  | .torch i => TorchItems.lift s i
  | .cow => Cows.punch s yaw pitch
  | .sheep => Sheep.punch s yaw pitch
  | .pig => Survival.punchPig s yaw pitch
  | .spider => SpiderPlay.punch s yaw pitch
  | .skeleton => Ranged.punch s yaw pitch
  | .resident i => s.withResident i (fun n => Survival.punch n yaw pitch)
      (fun n => Ranged.punch n yaw pitch) (fun n => SpiderPlay.punch n yaw pitch)
  | .creature => Survival.punch s yaw pitch

theorem restore_exclusive (v : Save) (s : Session) (restored : v.restore = .ok s) :
    s.ridingBoat = none ∨ s.ridingCart = none := by
  unfold Save.restore at restored
  split at restored
  · cases restored
  · dsimp only at restored
    split at restored
    · cases restored
    · cases restored
      change v.ridingBoat = none ∨ (if v.ridingBoat.isSome then none else v.ridingCart) = none
      cases v.ridingBoat <;> simp

end Voxel.Transport
