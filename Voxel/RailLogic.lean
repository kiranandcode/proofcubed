import Voxel.Rails

namespace Voxel.RailLogic
open Rails

private def directions := [Dir.north, .east, .south, .west]

private def flatShapes : List Shape := [0,1,6,7,8,9]

private def inclinedShapes : List Shape := [2,3,4,5]

private def portList (s : Shape) : List Dir :=
  let (a,b) := shapePorts s
  [a,b]

def shapeAt (t : Layout) (p : Pos) : Shape := Id.run do
  if let some stored := t.shapes[key p]? then return stored
  let (a,b) := ports t p
  let slope := gradeUp t p
  return ((flatShapes ++ inclinedShapes).find? fun s =>
    shapeGrade s == slope && (portList s).contains a && (portList s).contains b).getD 0

def links (p : Pos) (s : Shape) : List Pos :=
  (portList s).map fun d =>
    let q := d.move p
    { q with y := p.y + if shapeGrade s == some d then 1 else 0 }

def find (t : Layout) (q : Pos) : Option Pos :=
  ([q, {q with y := q.y+1}, {q with y := q.y-1}]).find? t.has

private def sameColumn (p q : Pos) : Bool := (p.x, p.z) == (q.x, q.z)

private def occupiedPorts (t : Layout) (p : Pos) : List Dir :=
  (portList (shapeAt t p)).filter fun d =>
    (find t (d.move p)).any fun q => (portList (shapeAt t q)).contains d.opposite

def accepts (t : Layout) (q p : Pos) : Bool :=
  let attached := occupiedPorts t q
  attached.length < 2 || attached.any (fun d => sameColumn (d.move q) p)

private def chooseRoute (straightOnly power : Bool) (neighbours : List Dir) : Shape := Id.run do
  let curves : List Shape := if power then [8,9,7,6] else [6,7,9,8]
  unless straightOnly do
    if let some curve := curves.find? (fun s => (portList s).all neighbours.contains) then return curve
  return if neighbours.contains .east || neighbours.contains .west then 1 else 0

def choose (straightOnly power n s w e : Bool) : Int :=
  let adjacent := [(.north,n),(.south,s),(.west,w),(.east,e)].filterMap
    fun (d,b) => if b then some (d : Dir) else none
  if adjacent.isEmpty then -1 else (chooseRoute straightOnly power adjacent).val

private def graded (t : Layout) (p : Pos) (flat : Shape) : Shape :=
  if flat.val > 1 then flat else
  (inclinedShapes.find? fun s =>
    let high := shapeGrade s
    high.any fun d => (portList flat).contains d && t.has { d.move p with y := p.y+1 }).getD flat

def chosen (t : Layout) (p : Pos) (power : Bool) : Shape :=
  let candidates := directions.filter fun d => (find t (d.move p)).any (fun q => accepts t q p)
  graded t p (chooseRoute (t.straightOnly p) power candidates)

def bend (t : Layout) (q p : Pos) : Layout :=
  let attached := occupiedPorts t q
  let available := directions.filter fun d => attached.contains d || sameColumn (d.move q) p
  t.setShape q (graded t q (chooseRoute (t.straightOnly q) (t.charged.contains (key q)) available))

def joinStep (p : Pos) (t : Layout) (c : Pos) : Layout :=
  match find t c with
  | none => t
  | some q => if accepts t q p then bend t q p else t

def reshape (t : Layout) (p : Pos) (shape : Shape) (force : Bool) : Layout :=
  if !force && shapeAt t p == shape then t
  else (links p shape).foldl (joinStep p) (t.setShape p shape)

def refresh (t : Layout) (p : Pos) (power force : Bool) : Layout :=
  reshape t p (chosen t p power) force

private def initialTrack (t : Layout) (p : Pos) (d : Dir) (boost power : Bool) : Layout :=
  let track := t.put p d boost
  {track with charged := if power && !boost then track.charged.insert (key p) else track.charged}

def place (t : Layout) (p : Pos) (d : Dir) (boost power : Bool) : Layout :=
  refresh (initialTrack t p d boost power) p power true

def placeDetector (t : Layout) (p : Pos) (d : Dir) : Layout :=
  let t := t.put p d
  refresh (({t with detectors := t.detectors.insert (key p)} : Layout).setShape p 0) p false true

def adjacent (t : Layout) (p : Pos) : Nat :=
  (directions.filter (fun d => (find t (d.move p)).isSome)).length

def junction (t : Layout) (p : Pos) : Bool := !t.straightOnly p && adjacent t p == 3

def note (t : Layout) (p : Pos) (power : Bool) : Layout :=
  {t with charged := if power then t.charged.insert (key p) else t.charged.erase (key p)}

def observe (t : Layout) (p : Pos) (power : Bool) : Layout :=
  if !t.has p || t.straightOnly p || t.charged.contains (key p) == power then t
  else if junction (note t p power) p then refresh (note t p power) p power false
  else note t p power

theorem setShape_cells (t : Layout) (p : Pos) (s : Shape) : (t.setShape p s).cells = t.cells := by
  unfold Layout.setShape; split <;> rfl

theorem setShape_powered (t : Layout) (p : Pos) (s : Shape) : (t.setShape p s).powered = t.powered := by
  unfold Layout.setShape; split <;> rfl

theorem bend_cells (t : Layout) (q p : Pos) : (bend t q p).cells = t.cells := by
  simp only [bend]; exact setShape_cells ..

theorem bend_powered (t : Layout) (q p : Pos) : (bend t q p).powered = t.powered := by
  simp only [bend]; exact setShape_powered ..

theorem joinStep_tracks (p : Pos) (t : Layout) (c : Pos) :
    (joinStep p t c).cells = t.cells ∧ (joinStep p t c).powered = t.powered := by
  unfold joinStep
  split
  · exact ⟨rfl,rfl⟩
  · split
    · exact ⟨bend_cells ..,bend_powered ..⟩
    · exact ⟨rfl,rfl⟩

theorem foldl_joinStep_tracks (p : Pos) (cs : List Pos) (t : Layout) :
    (cs.foldl (joinStep p) t).cells = t.cells ∧ (cs.foldl (joinStep p) t).powered = t.powered := by
  induction cs generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons c rest ih =>
    obtain ⟨hc,hp⟩ := ih (joinStep p t c)
    exact ⟨hc.trans (joinStep_tracks ..).1,hp.trans (joinStep_tracks ..).2⟩

theorem reshape_tracks (t : Layout) (p : Pos) (shape : Shape) (force : Bool) :
    (reshape t p shape force).cells = t.cells ∧ (reshape t p shape force).powered = t.powered := by
  unfold reshape
  split
  · exact ⟨rfl,rfl⟩
  · obtain ⟨hc,hp⟩ := foldl_joinStep_tracks p (links p shape) (t.setShape p shape)
    exact ⟨hc.trans (setShape_cells ..),hp.trans (setShape_powered ..)⟩

theorem refresh_tracks (t : Layout) (p : Pos) (power force : Bool) :
    (refresh t p power force).cells = t.cells ∧ (refresh t p power force).powered = t.powered :=
  reshape_tracks ..

theorem observe_tracks (t : Layout) (p : Pos) (power : Bool) :
    (observe t p power).cells = t.cells ∧ (observe t p power).powered = t.powered := by
  unfold observe
  split
  · exact ⟨rfl,rfl⟩
  · split
    · exact refresh_tracks (note t p power) p power false
    · exact ⟨rfl,rfl⟩

theorem place_tracks (t : Layout) (p : Pos) (d : Dir) (boost power : Bool) :
    (place t p d boost power).cells = (t.put p d boost).cells ∧
    (place t p d boost power).powered = (t.put p d boost).powered := by
  exact refresh_tracks (initialTrack t p d boost power) p power true

theorem choose_straight (power n s w e : Bool) :
    choose true power n s w e = -1 ∨ choose true power n s w e = 0 ∨ choose true power n s w e = 1 := by
  cases power <;> cases n <;> cases s <;> cases w <;> cases e <;> decide

theorem choose_isolated (straightOnly power : Bool) : choose straightOnly power false false false false = -1 := by
  cases straightOnly <;> cases power <;> decide

theorem choose_power_irrelevant (straightOnly n s w e : Bool)
    (few : [n,s,w,e].count true ≤ 2) :
    choose straightOnly true n s w e = choose straightOnly false n s w e := by
  revert few
  cases straightOnly <;> cases n <;> cases s <;> cases w <;> cases e <;> decide

theorem junction_switches :
    choose false false false true true true = 6 ∧ choose false true false true true true = 7 := by decide

end Voxel.RailLogic
