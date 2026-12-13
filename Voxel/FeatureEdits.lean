import Voxel.Pos

namespace Voxel.FeatureEdits

structure Write (Material : Type) where
  pos : Pos
  material : Material
  deriving BEq, Repr, Inhabited, DecidableEq

structure Journal (Material Cell : Type) where
  writes : Array (Write Material) := #[]
  index : Std.HashMap (Int × Int × Int) Cell := ∅
  deriving Inhabited

private def key (p : Pos) := (p.x,p.y,p.z)

def Journal.read (j : Journal Material Cell) (base : Pos → Cell) (p : Pos) : Cell :=
  match j.index[key p]? with
  | some value => value
  | none => base p

def Journal.write (j : Journal Material Cell) (observe : Material → Cell)
    (p : Pos) (m : Material) : Journal Material Cell :=
  ⟨j.writes.push ⟨p,m⟩, j.index.insert (key p) (observe m)⟩

def replay (edits : Array (Write Material)) (observe : Material → Cell)
    (base : Pos → Cell) (p : Pos) : Cell :=
  edits.toList.foldl (fun prior edit => if edit.pos = p then observe edit.material else prior) (base p)

def Journal.Agrees (j : Journal Material Cell) (observe : Material → Cell) : Prop :=
  ∀ base p, j.read base p = replay j.writes observe base p

theorem empty_agrees (observe : Material → Cell) : ({} : Journal Material Cell).Agrees observe := by
  intro base p
  simp [Journal.read, replay]

theorem write_agrees (j : Journal Material Cell) (observe : Material → Cell)
    (h : j.Agrees observe) (p : Pos) (m : Material) : (j.write observe p m).Agrees observe := by
  intro base q
  by_cases same : p = q
  · subst q
    simp [Journal.write, Journal.read, replay, List.foldl_append]
  · have distinct : key p ≠ key q := by
      cases p; cases q
      simpa [key] using same
    simpa [Journal.write, Journal.read, replay, List.foldl_append, same, distinct,
      Ne.symm distinct, Std.HashMap.getElem?_insert, beq_iff_eq] using h base q

theorem replay_indexed (observe : Material → Cell) (base : Pos → Cell)
    (edits : List (Write Material)) (p : Pos) :
    (edits.foldl (fun j e => j.write observe e.pos e.material) ({} : Journal Material Cell)).read base p =
      replay edits.toArray observe base p := by
  let append := fun (j : Journal Material Cell) (e : Write Material) => j.write observe e.pos e.material
  have spec (xs : List (Write Material)) (j : Journal Material Cell) (ok : j.Agrees observe) :
      (xs.foldl append j).Agrees observe ∧ (xs.foldl append j).writes.toList = j.writes.toList ++ xs := by
    induction xs generalizing j with
    | nil => exact ⟨ok, by simp⟩
    | cons e rest ih =>
      obtain ⟨agree, order⟩ := ih (append j e) (write_agrees j observe ok e.pos e.material)
      exact ⟨agree, by simpa [append, Journal.write, List.append_assoc] using order⟩
  obtain ⟨ok,order⟩ := spec edits {} (empty_agrees observe)
  simpa [replay, order, append] using ok base p

abbrev Command (Material : Type) := Pos ⊕ Write Material

private def advance (lookup : S → Pos → Cell) (put : S → Write Material → S)
    (state : S) : Command Material → Option Cell × S :=
  Sum.elim (fun p => (some (lookup state p), state)) (fun e => (none, put state e))

private def stateAt (step : S → I → O × S) (input : Nat → I) (start : S) : Nat → S
  | 0 => start
  | n+1 => (step (stateAt step input start n) (input n)).2

def observation (lookup : S → Pos → Cell) (put : S → Write Material → S)
    (start : S) (input : Nat → Command Material) (n : Nat) : Option Cell :=
  let step := advance lookup put
  (step (stateAt step input start n) (input n)).1

theorem stream_refinement (observe : Material → Cell) (base : Pos → Cell)
    (input : Nat → Command Material) (n : Nat) :
    observation (fun (j : Journal Material Cell) => j.read base)
        (fun j e => j.write observe e.pos e.material) {} input n =
      observation (fun edits => replay edits observe base)
        (fun edits e => edits.push e) #[] input n := by
  let fast := advance (fun (j : Journal Material Cell) => j.read base)
    (fun j e => j.write observe e.pos e.material)
  let slow := advance (fun edits => replay edits observe base)
    (fun (edits : Array (Write Material)) e => edits.push e)
  let j := stateAt fast input {}
  let edits := stateAt slow input #[]
  have rel (k : Nat) : (j k).Agrees observe ∧ (j k).writes = edits k := by
    induction k with
    | zero => exact ⟨empty_agrees observe, rfl⟩
    | succ k ih =>
      change (fast (j k) (input k)).2.Agrees observe ∧
        (fast (j k) (input k)).2.writes = (slow (edits k) (input k)).2
      cases input k with
      | inl p => exact ih
      | inr e => exact ⟨write_agrees _ _ ih.1 e.pos e.material,
          congrArg (fun xs => xs.push e) ih.2⟩
  change (fast (j n) (input n)).1 = (slow (edits n) (input n)).1
  cases input n with
  | inl p =>
    change (some ((j n).read base p)) = some (replay (edits n) observe base p)
    rw [(rel n).1 base p, (rel n).2]
  | inr e => rfl

end Voxel.FeatureEdits
