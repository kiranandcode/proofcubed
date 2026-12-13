import Voxel.Physics

namespace Voxel.WalkerMelee
open Physics

def firstOf (observe : α → Bool) (fallback : β) : List (List α × β) → β
  | [] => fallback
  | (guards, action) :: rest =>
    if guards.all observe then action else firstOf observe fallback rest

inductive Control where | fleeing | visible | ready
inductive Geometry where | inSightRange | near | aboveBottom | belowTop
abbrev Test := Sum Control Geometry
inductive Action where | flee | strike | hold deriving DecidableEq, BEq, Repr

def decideAction (observe : Test → Bool) : Action :=
  firstOf observe .hold [
    ([.inl .fleeing], .flee),
    ([.inl .visible, .inl .ready, .inr .near, .inr .aboveBottom, .inr .belowTop], .strike)]

structure Bounds where
  dx : Int
  dz : Int

  dy : Int

  feet : Int
  deriving Repr

def Bounds.ofBodies (player walker : Body) : Bounds :=
  ⟨player.x - walker.x, player.z - walker.z, player.eye.2.1 - walker.y, player.y - walker.y⟩

def Bounds.distanceSq (b : Bounds) : Int := b.dx*b.dx + b.dy*b.dy + b.dz*b.dz

def Bounds.test (b : Bounds) : Geometry → Bool
  | .inSightRange => b.distanceSq < 16000*16000
  | .near => b.distanceSq < 2000*2000
  | .aboveBottom => b.feet + 1800 > 0
  | .belowTop => b.feet < 1800

def acquire (bounds : Bounds) (visible : Unit → Bool) : Bool :=
  bounds.test .inSightRange && visible ()

theorem acquire_exact (b : Bounds) (v : Unit → Bool) :
    acquire b v = true ↔ b.distanceSq < 16000*16000 ∧ v () = true := by
  simp [acquire, Bounds.test]

def clockEdge (t : Nat) : Bool := t*2/5 < (t+1)*2/5

theorem clock_exact (n : Nat) : clockEdge n = true ↔ n*2/5 < (n+1)*2/5 := by
  simp [clockEdge]

structure Frame where
  edge : Bool
  fleeing : Bool
  visible : Unit → Bool
  bounds : Bounds

structure Outcome where
  cooldown : Nat
  damage : Nat
  deriving BEq, DecidableEq, Repr

def tick (f : Frame) (previous : Nat) : Outcome :=
  let remaining := previous - 1
  let control : Control → Bool := fun
    | .fleeing => f.fleeing
    | .visible => f.visible ()
    | .ready => remaining == 0
  if f.edge && decideAction (Sum.elim control f.bounds.test) = .strike then ⟨50,5⟩
  else ⟨remaining,0⟩

structure Observation where
  edge : Bool
  fleeing : Bool
  visible : Bool
  near : Bool
  aboveBottom : Bool
  belowTop : Bool

def observe (f : Frame) : Observation :=
  ⟨f.edge, f.fleeing, f.visible (), f.bounds.test .near,
    f.bounds.test .aboveBottom, f.bounds.test .belowTop⟩

def reference (o : Observation) (previous : Nat) : Outcome :=
  let idle : Outcome := ⟨previous - 1,0⟩
  if !o.edge then idle else if o.fleeing then idle else if !o.visible then idle
  else if previous > 1 then idle else if !o.near then idle
  else if !o.aboveBottom then idle else if !o.belowTop then idle else ⟨50,5⟩

theorem tick_reference (f : Frame) (n : Nat) : tick f n = reference (observe f) n := by
  cases f with
  | mk edge fleeing visible b =>
    by_cases h : 1 < n
    · have rem : n - 1 ≠ 0 := by omega
      cases edge <;> cases fleeing <;> cases hv : visible () <;>
        simp [tick, reference, observe, decideAction, firstOf, hv, h, rem]
    · have rem : n - 1 = 0 := by omega
      cases edge <;> cases fleeing <;> cases hv : visible () <;>
        cases hn : b.test .near <;> cases ha : b.test .aboveBottom <;>
        cases hb : b.test .belowTop <;>
        simp [tick, reference, observe, decideAction, firstOf, hv, hn, ha, hb, h, rem]

def trace (step : α → Nat → Outcome) : List α → Nat → List Outcome
  | [], _ => []
  | head :: rest, n =>
    let next := step head n
    next :: trace step rest next.cooldown

theorem trace_reference (frames : List Frame) (n : Nat) :
    trace tick frames n = trace reference (frames.map observe) n := by
  induction frames generalizing n with
  | nil => rfl
  | cons head rest ih => simp only [trace, List.map_cons, tick_reference, ih]

theorem damage_cases (f : Frame) (n : Nat) :
    (tick f n).damage = 0 ∨ (tick f n).damage = 5 := by
  dsimp only [tick]
  split <;> simp

theorem damage_bound (f : Frame) (n : Nat) : (tick f n).damage ≤ 5 := by
  rcases damage_cases f n with h | h <;> omega

end Voxel.WalkerMelee
