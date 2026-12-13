import Voxel.Rails
import Voxel.Sight

namespace Voxel.Torches
open Lean

def item := "default:torch"

inductive Mount where | floor | west | east | north | south
  deriving BEq, DecidableEq, Inhabited, Repr, ToJson, FromJson

structure Torch where
  cell : Pos
  mount : Mount
  deriving BEq, Inhabited, Repr, ToJson, FromJson

def Torch.support (t : Torch) : Pos := match t.mount with
  | .floor => {t.cell with y := t.cell.y-1}
  | .west => {t.cell with x := t.cell.x-1}
  | .east => {t.cell with x := t.cell.x+1}
  | .north => {t.cell with z := t.cell.z-1}
  | .south => {t.cell with z := t.cell.z+1}

def attach (support cell : Pos) : Option Torch :=
  ([Mount.floor,.west,.east,.north,.south].map (fun m => Torch.mk cell m)).find? (·.support == support)

def supported (w : World) (t : Torch) : Bool :=
  let base := w.get t.support
  w.get t.cell == .air && !base.passable && !base.isLeaves && base != .farmland

def placement (w : World) (support cell : Pos) : Option Torch :=
  if (cell.x-support.x).natAbs+(cell.y-support.y).natAbs+(cell.z-support.z).natAbs != 1 then none else
  let viable := fun t => supported w t
  ((attach support cell).filter viable).orElse fun _ =>
    ([Mount.west,.east,.north,.south,.floor].map (Torch.mk cell)).find? viable

def Torch.pickBox (t : Torch) : Sight.Point × Sight.Point :=
  let (lo,hi) : Sight.Point × Sight.Point := match t.mount with
    | .floor => ((400,0,400),(600,600,600))
    | .west => ((0,200,350),(300,800,650))
    | .east => ((700,200,350),(1000,800,650))
    | .north => ((350,200,0),(650,800,300))
    | .south => ((350,200,700),(650,800,1000))
  let translate := fun (p : Sight.Point) =>
    (1000*t.cell.x+p.1,1000*t.cell.y+p.2.1,1000*t.cell.z+p.2.2)
  (translate lo,translate hi)

def Torch.point (t : Torch) (n : Int) : Sight.Point :=
  let (dx,dz) : Int × Int := match t.mount with
    | .floor => (0,0) | .west => (-1,0) | .east => (1,0) | .north => (0,-1) | .south => (0,1)
  let offset := 442-26*n
  let y := if t.mount == .floor then n*78 else 185+n*72
  (t.cell.x*1000+500+dx*offset,t.cell.y*1000+y,t.cell.z*1000+500+dz*offset)

def neighbors (p : Pos) : List Pos :=
  [{p with x := p.x-1},{p with x := p.x+1},{p with y := p.y-1},
   {p with y := p.y+1},{p with z := p.z-1},{p with z := p.z+1}]

inductive Path (w : World) (sources : List Pos) : Nat → Pos → Prop where
  | start (seed : p ∈ sources) (openCell : (w.get p).passable = true) : Path w sources 0 p
  | extend (previous : Path w sources d p) (edge : q ∈ neighbors p)
      (openCell : (w.get q).passable = true) : Path w sources (d+1) q

theorem Path.passable (h : Path w sources d p) : (w.get p).passable = true := by
  cases h <;> assumption

private local instance : Hashable Pos := ⟨fun p => hash (p.x,p.y,p.z)⟩

structure Label (w : World) (sources : List Pos) (p : Pos) where
  distance : Fin 14
  path : Path w sources distance.val p

abbrev Field (w : World) (s : List Pos) := Std.DHashMap Pos (Label w s)

private def seed (w : World) (sources : List Pos) : Field w sources × List Pos := Id.run do
  let mut field : Field w sources := ∅
  let mut front := []
  for p in sources.attach do
    if h : (w.get p.val).passable then
      if !field.contains p.val then
        field := field.insert p.val ⟨0,.start p.property h⟩
        front := p.val::front
  return (field,front)

private def spread (w : World) (sources : List Pos) (wave : Field w sources × List Pos) :
    Field w sources × List Pos := Id.run do
  let mut field := wave.1
  let mut next := []
  for p in wave.2 do
    let some prev := field.get? p | continue
    if d : prev.distance.val+1 < 14 then
      for n in (neighbors p).attach do
        if !field.contains n.val then
          if h : (w.get n.val).passable then
            let v : Label w sources n.val := ⟨⟨prev.distance.val+1,d⟩,.extend prev.path n.property h⟩
            field := field.insert n.val v
            next := n.val::next
  return (field,next)

def flood (w : World) (sources : List Pos) : Field w sources := Id.run do
  let mut state := seed w sources
  for _ in [:13] do
    if state.2.isEmpty then break
    state := spread w sources state
  return state.1

def Field.level (f : Field w sources) (p : Pos) : Nat :=
  match f.get? p with | none => 0 | some v => 14-v.distance.val

theorem level_bounded (f : Field w sources) (p : Pos) : f.level p ≤ 14 := by
  unfold Field.level
  split <;> omega

theorem lit_has_path (f : Field w sources) (p : Pos) (lit : f.level p > 0) :
    ∃ d, d < 14 ∧ Path w sources d p ∧ f.level p + d = 14 := by
  unfold Field.level at *
  split at lit
  · omega
  · rename_i v h
    exact ⟨v.distance.val,v.distance.isLt,v.path,by simp⟩

theorem solid_dark (f : Field w sources) (p : Pos) (wall : (w.get p).passable = false) : f.level p = 0 := by
  by_cases lit : f.level p > 0
  · obtain ⟨_,_,route,_⟩ := lit_has_path f p lit
    have := route.passable
    simp_all
  · omega

end Voxel.Torches
