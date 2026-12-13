import Voxel.Pos

namespace Voxel.RandomTick

abbrev Column := Int × Int

def column (p : Pos) : Column := (p.x/16,p.z/16)

abbrev Active := Std.HashMap Column (Std.HashSet (Int × Int × Int))

def Active.has (a : Active) (p : Pos) : Bool :=
  (a.get? (column p)).any (·.contains (p.x,p.y,p.z))

def Active.wake (a : Active) (p : Pos) : Active :=
  if p.y < 0 || p.y ≥ 128 then a else
    a.insert (column p) ((a.getD (column p) ∅).insert (p.x,p.y,p.z))

def Active.sleep (a : Active) (p : Pos) : Active :=
  match a[column p]? with
  | none => a
  | some old =>
    let rest := old.erase (p.x,p.y,p.z)
    if rest.isEmpty then a.erase (column p) else a.insert (column p) rest

def Active.points (a : Active) : Array Pos := Id.run do
  let mut points := #[]
  for (_,cells) in a do
    for (x,y,z) in cells do points := points.push ⟨x,y,z⟩
  return points

def next (s : UInt32) : UInt32 := 3*s + 1013904223

def position (c : Column) (s : UInt32) : Pos :=
  ⟨16*c.1+((s.toNat/4)%16 : Nat), (s.toNat/262144)%128,16*c.2+((s.toNat/1024)%16 : Nat)⟩

theorem position_bounds (c : Column) (s : UInt32) :
    column (position c s) = c ∧ 0 ≤ (position c s).y ∧ (position c s).y < 128 := by
  rcases c with ⟨x,z⟩
  simp [position,column,Prod.ext_iff] <;> omega

def coefficients : Nat → UInt32 × UInt32
  | 0 => (1,0)
  | n+1 => let (m,b) := coefficients n; (3*m,3*b+1013904223)

def jump (n : Nat) (s : UInt32) := (coefficients n).1*s+(coefficients n).2

def steps : Nat → UInt32 → UInt32
  | 0,s => s
  | n+1,s => next (steps n s)

theorem jump_exact (n : Nat) (s : UInt32) : jump n s = steps n s := by
  induction n with
  | zero => simp [jump,coefficients,steps]
  | succ n ih =>
    rw [steps,← ih]
    simp [jump,coefficients,next,UInt32.mul_add,UInt32.mul_assoc,UInt32.add_assoc]

private def columnTransform := coefficients 80

def skipColumn (s : UInt32) : UInt32 := columnTransform.1*s+columnTransform.2

theorem skipColumn_exact (s : UInt32) : skipColumn s = steps 80 s := jump_exact 80 s

private def transform (t : UInt32 × UInt32) (s : UInt32) := t.1*s+t.2

private def compose (t : UInt32 × UInt32) : Nat → UInt32 × UInt32
  | 0 => (1,0)
  | n+1 => let (m,b) := compose t n; (m*t.1,m*t.2+b)

private def iterate (t : UInt32 × UInt32) : Nat → UInt32 → UInt32
  | 0,s => s
  | n+1,s => iterate t n (transform t s)

private theorem iterate_affine (t : UInt32 × UInt32) (n : Nat) (s : UInt32) :
    iterate t n s = transform (compose t n) s := by
  induction n generalizing s with
  | zero => simp [iterate,compose,transform]
  | succ n ih =>
    simp [iterate,ih,transform,compose,UInt32.mul_add,UInt32.mul_assoc,UInt32.add_assoc]

def skipColumns := iterate columnTransform
private def emptyTransform := compose columnTransform 361
def skipEmptyTick := transform emptyTransform

theorem skipEmptyTick_exact (s : UInt32) : skipEmptyTick s = skipColumns 361 s :=
  (iterate_affine columnTransform 361 s).symm

def grid (p : Pos) : List Column :=
  (List.range 19).flatMap fun (dx : Nat) => (List.range 19).map fun (dz : Nat) =>
    ((column p).1+(dx : Int)-9,(column p).2+(dz : Int)-9)

private def packed (v : Int) : UInt32 :=
  (UInt32.ofInt v &&& 0x7fff) ||| (if v < 0 then 0x8000 else 0)

private def bucket (c : Column) : Nat :=
  let h := (packed c.1 <<< 16) ||| packed c.2
  let h := h ^^^ (h >>> 20) ^^^ (h >>> 12)
  ((h ^^^ (h >>> 7) ^^^ (h >>> 4)) &&& 511).toNat

private def traversalKey (warm : Bool) (c : Column) (i : Nat) : Nat :=
  let reversals := if warm then 0 else [12,24,48,96,192].countP (i ≤ ·)
  bucket c * 722 + (if reversals % 2 == 0 then 360-i else 361+i)

def columns (p : Pos) (warm : Bool := false) : List Column :=
  let keyed := (grid p).zipIdx.map fun (c,i) => (traversalKey warm c i,c)
  (keyed.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd

theorem columns_perm (p : Pos) (warm : Bool) : (columns p warm).Perm (grid p) := by
  unfold columns
  apply List.Perm.trans (List.Perm.map Prod.snd (List.mergeSort_perm ..))
  simp [List.map_map,Function.comp_def]

theorem columns_count (p : Pos) (warm : Bool := false) : (columns p warm).length = 361 := by
  rw [(columns_perm p warm).length_eq]
  simp [grid,List.length_flatMap]
  decide

theorem mem_columns (p : Pos) (warm : Bool) (c : Column) :
    c ∈ columns p warm ↔
    (column p).1-9 ≤ c.1 ∧ c.1 ≤ (column p).1+9 ∧
    (column p).2-9 ≤ c.2 ∧ c.2 ≤ (column p).2+9 := by
  rw [(columns_perm p warm).mem_iff]
  simp only [grid,List.mem_flatMap,List.mem_range,List.mem_map,Prod.ext_iff]
  constructor
  · rintro ⟨i,hi,j,hj,hx,hz⟩
    omega
  · intro h
    refine ⟨(c.1+9-(column p).1).toNat,?_,(c.2+9-(column p).2).toNat,?_,?_,?_⟩ <;> omega

private def samples (visit : α → Pos → α) (c : Column) : Nat → UInt32 → α → α
  | 0,_,a => a
  | n+1,s,a =>
    let u := next s
    samples visit c n u (visit a (position c u))

def sweep (visit : α → Pos → α) (awake : α → Column → Bool)
    (cs : List Column) (s : UInt32) (a : α) : α × UInt32 :=
  match cs with
  | [] => (a,s)
  | c :: rest =>
    let a := if awake a c then samples visit c 80 s a else a
    sweep visit awake rest (skipColumn s) a

private theorem samples_preserves (P : α → Prop) (visit : α → Pos → α)
    (h : ∀ a p, P a → P (visit a p)) (c : Column) (n : Nat) (s : UInt32) (a : α)
    (initial : P a) : P (samples visit c n s a) := by
  induction n generalizing a s with
  | zero => exact initial
  | succ n ih => exact ih _ _ (h _ _ initial)

theorem sweep_preserves (P : α → Prop) (visit : α → Pos → α) (awake : α → Column → Bool)
    (h : ∀ a p, P a → P (visit a p)) (cs : List Column) (s : UInt32) (a : α) (initial : P a) :
    P (sweep visit awake cs s a).1 := by
  induction cs generalizing a s with
  | nil => exact initial
  | cons c rest ih =>
    simp only [sweep]
    apply ih
    split
    · exact samples_preserves P visit h _ _ _ _ initial
    · exact initial

end Voxel.RandomTick
