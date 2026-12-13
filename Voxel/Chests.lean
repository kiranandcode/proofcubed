import Voxel.World
import Voxel.Slots

namespace Voxel.Chests
open Crafting

abbrev Table := Array (Pos × Array Stack)
def size : Nat := 27
def blank : Array Stack := Array.replicate size {}

private def find (q : Pos) : List (Pos × Array Stack) → Option (Array Stack)
  | [] => none
  | (p,cells)::tail => if q = p then some cells else find q tail

def dispenserBlank : Array Stack := Array.replicate 9 {}

def getWith (empty : Array Stack) (t : Table) (p : Pos) : Array Stack :=
  ((t.find? fun row => decide (p = row.1)).map Prod.snd).getD empty

abbrev get := getWith blank

private theorem get_spec (empty : Array Stack) (t : Table) (p : Pos) : getWith empty t p = (find p t.toList).getD empty := by
  have lookup (xs : List (Pos × Array Stack)) :
      ((xs.find? fun row => decide (p = row.1)).map Prod.snd) = find p xs := by
    induction xs with
    | nil => rfl
    | cons row xs ih =>
      obtain ⟨q,v⟩ := row
      by_cases h : p = q <;> simp [List.find?,find,h,ih]
  unfold getWith
  rw [← Array.find?_toList,lookup]

private def without (p : Pos) : List (Pos × Array Stack) → List (Pos × Array Stack)
  | [] => []
  | kv::tail => if kv.1 = p then without p tail else kv::without p tail

def erase (t : Table) (p : Pos) : Table := (without p t.toList).toArray

def putWith (empty : Array Stack) (t : Table) (p : Pos) (cells : Array Stack) : Table :=
  let other := without p t.toList
  if cells = empty then other.toArray else ((p,cells)::other).toArray

abbrev put := putWith blank

private theorem lookup_without (p q : Pos) (t : List (Pos × Array Stack)) :
    find q (without p t) = if q = p then none else find q t := by
  induction t with
  | nil => simp [without,find]
  | cons head t ih =>
    obtain ⟨k,v⟩ := head
    by_cases kp : k = p <;> by_cases qk : q = k <;> by_cases qp : q = p <;>
      simp_all [without,find]

@[simp] theorem getWith_putWith (empty : Array Stack) (t : Table) (p : Pos) (cells : Array Stack) :
    getWith empty (putWith empty t p cells) p = cells := by
  unfold putWith
  split
  · rename_i h
    simpa [get_spec,lookup_without] using h.symm
  · simp [get_spec,find]

@[simp] theorem get_put (t : Table) (p : Pos) (cells : Array Stack) :
    get (put t p cells) p = cells := getWith_putWith ..

theorem getWith_putWith_other (empty fallback : Array Stack) (t : Table) (p q : Pos) (cells : Array Stack) (other : q ≠ p) :
    getWith fallback (putWith empty t p cells) q = getWith fallback t q := by
  unfold putWith
  split <;> simp [get_spec,find,lookup_without,other]

theorem get_put_other (t : Table) (p q : Pos) (cells : Array Stack) (other : q ≠ p) :
    get (put t p cells) q = get t q := getWith_putWith_other _ _ _ _ _ _ other

@[simp] theorem get_erase (t : Table) (p : Pos) : get (erase t p) p = blank := by
  simp [get,get_spec,erase,lookup_without]

theorem get_erase_other (t : Table) (p q : Pos) (other : q ≠ p) : get (erase t p) q = get t q := by
  simp [get,get_spec,erase,lookup_without,other]

inductive View where
  | dispenser (p : Pos)
  | single (p : Pos)
  | joined (first second : Pos) (distinct : first ≠ second)
  deriving DecidableEq, Repr

def neighbors (w : World) (p : Pos) : List Pos :=
  [{p with x := p.x-1}, {p with x := p.x+1}, {p with z := p.z-1}, {p with z := p.z+1}].filter
    (fun q => w.get q == .chest)

def canPlace (w : World) (p : Pos) : Bool :=
  match neighbors w p with
  | [] => true
  | [q] => (neighbors w q).isEmpty
  | _ => false

def view (w : World) (p : Pos) : View := Id.run do
  if w.get p == .dispenser then return .dispenser p
  let [q] := neighbors w p | return .single p

  if neighbors w q != [p] then return .single p
  if h : p = q then return .single p else
    if p.x < q.x || p.z < q.z then return .joined p q h else return .joined q p (Ne.symm h)

def View.large : View → Bool | .joined .. => true | _ => false

def View.contains : View → Pos → Bool
  | .dispenser p, q | .single p, q => p == q
  | .joined a b _, q => a == q || b == q

def View.lidsClear (v : View) (w : World) : Bool :=
  let clear := fun (p : Pos) =>
    let above := w.get {p with y := p.y+1}
    above.passable || above.seeThrough || above == .farmland || above == .flora .cactus
  match v with | .dispenser _ => true | .single p => clear p | .joined a b _ => clear a && clear b

def View.usable (v : View) (tile : Pos → Block → Bool) : Bool :=
  match v with
  | .dispenser p => tile p .dispenser
  | .single p => tile p .chest
  | .joined a b _ => tile a .chest && tile b .chest

theorem View.joined_usable_iff (a b : Pos) (h : a ≠ b) (tile : Pos → Block → Bool) :
    (View.joined a b h).usable tile = true ↔ tile a .chest = true ∧ tile b .chest = true := by
  simp [View.usable]

def faceTile (w : World) (p : Pos) (side : Nat) : Nat := Id.run do
  if side ≤ 1 then return if w.get p == .dispenser then 62 else 25
  let occludes := fun (q : Pos) => !(w.get q).passable && w.get q != .farmland
  let west := fun (q : Pos) => {q with x := q.x-1}
  let east := fun (q : Pos) => {q with x := q.x+1}
  let north := fun (q : Pos) => {q with z := q.z-1}
  let south := fun (q : Pos) => {q with z := q.z+1}
  match view w p with
  | .dispenser _ => if side == 2 then return 46 else return 45
  | .single _ =>
    let front := if occludes (east p) && !occludes (west p) then 4
      else if occludes (west p) && !occludes (east p) then 5
      else if occludes (south p) && !occludes (north p) then 2 else 3
    return if side == front then 27 else 26
  | .joined a b _ =>
    let alongX := a.x != b.x
    if (alongX && side ≥ 4) || (!alongX && side < 4) then return 26
    let back := if alongX then north else west
    let front := if alongX then south else east
    let flip := (occludes (front a) || occludes (front b)) && !(occludes (back a) || occludes (back b))
    let latch := if alongX then (if flip then 2 else 3) else (if flip then 4 else 5)
    let right := (p == a) != (if alongX then side == 3 else side == 4)
    return (if side == latch then 41 else 57) + (if right then 1 else 0)

def View.read (v : View) (t : Table) : Array Stack :=
  match v with | .dispenser p => getWith dispenserBlank t p | .single p => get t p | .joined a b _ => get t a ++ get t b

def View.write (v : View) (t : Table) (cells : Array Stack) : Table :=
  match v with
  | .dispenser p => putWith dispenserBlank t p cells
  | .single p => put t p cells
  | .joined a b _ => put (put t a (cells.extract 0 size)) b (cells.extract size cells.size)

@[simp] theorem View.read_write (v : View) (t : Table) (cells : Array Stack) :
    v.read (v.write t cells) = cells := by
  cases v with
  | dispenser p => exact getWith_putWith ..
  | single p => exact get_put ..
  | joined a b h =>
    simp only [View.read, View.write, get_put_other _ _ _ _ h, get_put, Array.extract_append_extract]
    simp [Nat.le_max_right]

theorem View.write_other (v : View) (t : Table) (cells : Array Stack) (q : Pos)
    (h : v.contains q = false) : get (v.write t cells) q = get t q := by
  cases v with
  | dispenser p =>
    simp [View.contains] at h
    exact getWith_putWith_other _ _ _ _ _ _ (Ne.symm h)
  | single p =>
    simp [View.contains] at h
    exact get_put_other _ _ _ _ (Ne.symm h)
  | joined a b neq =>
    simp [View.contains] at h
    rw [View.write, get_put_other _ _ _ _ (Ne.symm h.2), get_put_other _ _ _ _ (Ne.symm h.1)]

end Voxel.Chests
