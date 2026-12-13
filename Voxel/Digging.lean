import Voxel.Tools

namespace Voxel.Digging

structure Target where
  cell : Pos
  material : Block
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited

inductive View where
  | miss
  | entity
  | block (target : Target) (strength : Float32)
  deriving Inhabited

structure Progress where
  target : Option Target := none
  damage : Float32 := 0
  cooldown : Nat := 0
  missDelay : Nat := 0
  repeatIn : Nat := 0
  deriving Inhabited

def remembered (p : Progress) : Pos := (p.target.map Target.cell).getD ⟨-1,-1,-1⟩

def release (p : Progress) : Progress := {p with damage := 0, cooldown := 0, missDelay := 0}

def hold (p : Progress) (t : Target) (strength : Float32) : Progress × Option Pos :=
  if p.cooldown > 0 then ({p with cooldown := p.cooldown-1},none)
  else if remembered p != t.cell then ({p with target := some t, damage := 0},none)
  else
    let total := p.damage + strength
    if total ≥ 1 then ({p with target := some t, damage := 0, cooldown := 5},some t.cell)
    else ({p with target := some t, damage := total},none)

private def click (p : Progress) (v : View) : Progress × Option Pos :=
  if p.missDelay > 0 then (p,none) else
  match v with
  | .miss => ({p with missDelay := 10},none)
  | .entity => (p,none)
  | .block t strength => (p,if strength ≥ 1 then some t.cell else none)

def step (p : Progress) (v : View) (pressed held : Bool) : Progress × Option Pos := Id.run do
  let (p,first) := if pressed then click p v else (p,none)
  let wait := if pressed then 5 else p.repeatIn-1
  let p := {p with missDelay := p.missDelay-1, repeatIn := wait}
  let repeatClick := held && wait == 0
  let (p,again) := if repeatClick then click {p with repeatIn := 5} v else (p,none)
  let instant := first <|> again
  if !held then return (release p,instant)
  if p.missDelay > 0 then return (p,instant)
  let .block t strength := v | return (release p,instant)
  let (p,done_) := hold p t (if instant.isSome then 0 else strength)
  return (p,instant <|> done_)

theorem release_cancels (p : Progress) :
    (release p).cooldown = 0 ∧ (release p).damage = 0 ∧ remembered (release p) = remembered p := by
  exact ⟨rfl,rfl,rfl⟩

theorem cooldown_blocks (p : Progress) (t : Target) (strength : Float32) (h : 0 < p.cooldown) :
    hold p t strength = ({p with cooldown := p.cooldown-1},none) := by simp [hold,h]

theorem retarget_acquires (p : Progress) (t : Target) (strength : Float32) (ready : p.cooldown = 0)
    (different : remembered p ≠ t.cell) :
    hold p t strength = ({p with target := some t, damage := 0},none) := by simp [hold,ready,different]

theorem finish_iff (p : Progress) (t : Target) (strength : Float32) :
    (hold p t strength).2 = some t.cell ↔
      p.cooldown = 0 ∧ remembered p = t.cell ∧ p.damage+strength ≥ 1 := by
  by_cases waiting : 0 < p.cooldown
  · simp [hold,waiting,Nat.ne_of_gt waiting]
  · have zero := Nat.eq_zero_of_not_pos waiting
    by_cases same : remembered p = t.cell <;> by_cases enough : p.damage+strength ≥ 1 <;>
      simp [hold,zero,same,enough]

theorem recovery_holds (p : Progress) (t : Target) (strength : Float32)
    (waiting : p.cooldown > 0) (slow : ¬strength ≥ 1) (clear : p.missDelay = 0) (pressed : Bool) :
    (step p (.block t strength) pressed true).2 = none := by
  cases pressed <;> by_cases repeatNow : p.repeatIn-1 = 0 <;>
    simp [step,click,hold,waiting,slow,clear,repeatNow]

theorem instant_pressed (p : Progress) (t : Target) (strength : Float32)
    (ready : p.missDelay = 0) (fast : strength ≥ 1) (held : Bool) :
    (step p (.block t strength) true held).2 = some t.cell := by
  cases held <;> simp [step,click,ready,fast]

end Voxel.Digging
