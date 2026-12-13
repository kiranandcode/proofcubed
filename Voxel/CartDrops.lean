import Voxel.Drops
import Voxel.JavaRandom

namespace Voxel.CartDrops
open Crafting

private def unitDraw : StateM JavaRandom.RNG Float := do
  let n ← JavaRandom.bits 32
  return n.toFloat / 4294967296

structure Random where
  rng : JavaRandom.RNG
  spare : Option Float := none
  deriving Inhabited

private partial def pair (rng : JavaRandom.RNG) : Float × Float × JavaRandom.RNG :=
  let (a,r) := unitDraw rng
  let (b,r) := unitDraw r
  let x := 2*a-1; let y := 2*b-1
  let sq := x*x+y*y
  if sq >= 1 || sq == 0 then pair r else
    let scale := Float.sqrt ((-2*Float.log sq)/sq)
    (x*scale,y*scale,r)

private def gaussian (r : Random) : Float × Random :=
  match r.spare with
  | some v => (v,{r with spare := none})
  | none => let (a,b,rng) := pair r.rng; (a,⟨rng,some b⟩)

private def offset : StateM JavaRandom.RNG Float := do
  let n ← JavaRandom.bits 24
  return (n.toUInt32.toFloat32 / 16777216 * 0.8 + 0.1).toFloat

private def mm (v : Float) := (v*1000).round.toInt64.toInt
private def speed (v : Float32) := (v.toFloat*20000).round.toInt64.toInt

private def fragment (template : Drops.Item) (r : Random) : Drops.Item × Random :=
  let (vx,r) := gaussian r
  let (vy,r) := gaussian r
  let (vz,r) := gaussian r
  ({template with vx := speed (vx.toFloat32*0.05),vy := speed (vy.toFloat32*0.05+0.2),
                  vz := speed (vz.toFloat32*0.05)},r)

private def drawSize (r : Random) : Nat × Random :=
  let draw := JavaRandom.bounded 21 r.rng
  (draw.1,{r with rng := draw.2})

private def pieces (t : Drops.Item) : Nat → Nat → Random → Array Drops.Item → Array Drops.Item × Random
  | 0,_,r,acc => (acc,r)
  | fuel+1,remaining,r,acc =>
    if remaining == 0 then (acc,r) else
      let choice := drawSize r
      let count := min remaining (choice.1+10)
      let frag := fragment t choice.2
      pieces t fuel (remaining-count) frag.2 (acc.push {frag.1 with count})

private theorem pieces_quantity (t : Drops.Item) (fuel n : Nat) (r : Random) (acc : Array Drops.Item)
    (bound : n ≤ fuel) : Drops.quantity (pieces t fuel n r acc).1 = Drops.quantity acc+n := by
  induction fuel generalizing n r acc with
  | zero =>
    have h : n = 0 := by omega
    simp [pieces,h]
  | succ fuel ih =>
    rw [pieces]
    split
    · rename_i h; simp_all
    · rename_i h
      have pos : 0 < n := by simpa using Nat.pos_of_ne_zero (by simpa using h)
      have decrease : n - min n ((drawSize r).1+10) ≤ fuel := by omega
      rw [ih _ _ _ decrease]
      simp only [Drops.quantity,Array.toList_push,List.map_append,List.map_cons,List.map_nil,List.sum_append,
                 List.sum_cons,List.sum_nil,Nat.add_zero]
      omega

private theorem push_named (xs : Array Drops.Item) (d : Drops.Item) (name : String) (wear : Nat) :
    Drops.quantityOf (xs.push d) name wear = Drops.quantityOf xs name wear +
      (if d.name == name && d.wear == wear then d.count else 0) := by
  change Drops.quantityOf (xs.push d) name wear = Drops.quantityOf xs name wear + _
  simp only [Drops.quantityOf, Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

private theorem pieces_named (t : Drops.Item) (fuel n : Nat) (r : Random) (acc : Array Drops.Item)
    (name : String) (wear : Nat) (bound : n ≤ fuel) :
    Drops.quantityOf (pieces t fuel n r acc).1 name wear = Drops.quantityOf acc name wear +
      (if t.name == name && t.wear == wear then n else 0) := by
  induction fuel generalizing n r acc with
  | zero =>
    have h : n = 0 := by omega
    simp [pieces,h]
  | succ fuel ih =>
    rw [pieces]
    split
    · rename_i h; simp_all
    · rename_i h
      have pos : 0 < n := by simpa using Nat.pos_of_ne_zero (by simpa using h)
      have decrease : n - min n ((drawSize r).1+10) ≤ fuel := by omega
      rw [ih _ _ _ decrease,push_named]
      have sameN : (fragment t (drawSize r).2).1.name = t.name := rfl
      have sameW : (fragment t (drawSize r).2).1.wear = t.wear := rfl
      simp only [sameN,sameW]
      split <;> omega

private def slot (center : Float × Float × Float) (state : Array Drops.Item × Random)
    (s : Stack) : Array Drops.Item × Random :=
  if s.count == 0 then state else
    let x := offset state.2.rng
    let y := offset x.2
    let z := offset y.2
    let t : Drops.Item := {
      name := s.name, wear := s.wear, count := 0, delay := 0, throwPhase := some 0
      x := mm (center.1+x.1), y := mm (center.2.1+y.1)-125, z := mm (center.2.2+z.1)}
    pieces t s.count s.count {state.2 with rng := z.2} state.1

def spill (center : Float × Float × Float) (seed : Nat) (cargo : Array Stack) (drops : Array Drops.Item) :=
  (cargo.foldl (slot center) (drops,⟨JavaRandom.seed seed,none⟩)).1

private def component (center : Float × Float × Float) (name : String) (rng : JavaRandom.RNG) :
    Drops.Item × JavaRandom.RNG :=
  let hover := unitDraw rng
  let yaw := unitDraw hover.2
  let x := unitDraw yaw.2
  let z := unitDraw x.2
  let kick := fun (d : Float) => speed ((d*(0.2 : Float32).toFloat-(0.1 : Float32).toFloat).toFloat32)
  ({name, count := 1, x := mm center.1, y := mm center.2.1-125, z := mm center.2.2,
    vx := kick x.1, vy := speed 0.2, vz := kick z.1, delay := 25, throwPhase := some 0},z.2)

def rideable (center : Float × Float × Float) (seed : Nat) (name : String) (drops : Array Drops.Item) :=
  drops.push (component center name (JavaRandom.seed seed)).1

@[simp] theorem rideable_quantity (center : Float × Float × Float) (seed : Nat) (name : String)
    (drops : Array Drops.Item) : Drops.quantity (rideable center seed name drops) = Drops.quantity drops+1 := by
  simp [rideable,component,Drops.quantity,Array.foldl_push]

def components (center : Float × Float × Float) (seed emitted : Nat) (cart chest : String)
    (drops : Array Drops.Item) : Array Drops.Item :=
  let r := (8*emitted).repeat JavaRandom.step (JavaRandom.seed seed)
  let first := component center cart r
  let second := component center chest first.2
  (drops.push first.1).push second.1

@[simp] theorem components_quantity (center : Float × Float × Float) (seed emitted : Nat) (cart chest : String)
    (drops : Array Drops.Item) :
    Drops.quantity (components center seed emitted cart chest drops) = Drops.quantity drops + 2 := by
  simp [components,Drops.quantity,component]

theorem spill_quantity (center : Float × Float × Float) (seed : Nat) (cargo : Array Stack) (drops : Array Drops.Item) :
    Drops.quantity (spill center seed cargo drops) = Drops.quantity drops+(cargo.toList.map Stack.count).sum := by
  have loop (xs : List Stack) (state : Array Drops.Item × Random) :
      Drops.quantity (xs.foldl (slot center) state).1 = Drops.quantity state.1+(xs.map Stack.count).sum := by
    induction xs generalizing state with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih]
      unfold slot
      split
      · rename_i empty; simp_all
      · rw [pieces_quantity _ _ _ _ _ (Nat.le_refl _)]; omega
  simpa [spill,Array.foldl_toList] using loop cargo.toList (drops,⟨JavaRandom.seed seed,none⟩)

theorem spill_named (center : Float × Float × Float) (seed : Nat) (cargo : Array Stack) (drops : Array Drops.Item)
    (name : String) (wear : Nat) :
    Drops.quantityOf (spill center seed cargo drops) name wear =
      Drops.quantityOf drops name wear + Drops.collectedOf cargo.toList name wear := by
  have one (st : Array Drops.Item × Random) (a : Stack) :
      Drops.quantityOf (slot center st a).1 name wear =
        Drops.quantityOf st.1 name wear + Drops.collectedOf [a] name wear := by
    unfold slot
    split
    · rename_i empty
      change _ = _+((if a.name == name && a.wear == wear then a.count else 0)+0)
      simp [beq_iff_eq.mp empty]
    · rw [pieces_named _ _ _ _ _ _ _ (Nat.le_refl _)]
      change _ = _+((if a.name == name && a.wear == wear then a.count else 0)+0)
      simp
  have loop (xs : List Stack) (st : Array Drops.Item × Random) :
      Drops.quantityOf (xs.foldl (slot center) st).1 name wear =
        Drops.quantityOf st.1 name wear + Drops.collectedOf xs name wear := by
    induction xs generalizing st with
    | nil => simp [Drops.collectedOf]
    | cons a xs ih =>
      simp only [List.foldl_cons]
      rw [ih,one]
      simp [Drops.collectedOf,Nat.add_assoc]
  simpa [spill,Array.foldl_toList] using loop cargo.toList (drops,⟨JavaRandom.seed seed,none⟩)

end Voxel.CartDrops
