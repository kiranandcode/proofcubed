import Voxel.World
import Lean.Data.Json.FromToJson.Basic

namespace Voxel.Redstone

inductive PlateKind where
  | wood | stone
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

abbrev PlateTime := Fin 24000
private local instance : Lean.ToJson PlateTime := ⟨fun t => Lean.toJson t.val⟩
private local instance : Lean.FromJson PlateTime where
  fromJson? j := do
    let k : Nat ← Lean.fromJson? j
    if h : k < 24000 then return ⟨k,h⟩ else throw "Invalid pressure plate deadline"

def plateTime (tick : Nat) : PlateTime := ⟨tick%24000,Nat.mod_lt _ (by decide)⟩

def samplePlate (now : PlateTime) (occupied : Bool) (deadline : Option PlateTime) : Option PlateTime :=
  if deadline.isSome && deadline != some now then deadline else
    if occupied then some (plateTime (now.val+20)) else none

theorem plate_activates (now : PlateTime) :
    samplePlate now true none = some (plateTime (now.val+20)) := rfl

theorem plate_releases (now : PlateTime) : samplePlate now false (some now) = none := by
  simp [samplePlate]

theorem plate_holds (now due : PlateTime) (h : due ≠ now) (occupied : Bool) :
    samplePlate now occupied (some due) = some due := by simp [samplePlate,h]

inductive Part where
  | wire | lever (on : Bool) | lamp | plate (kind : PlateKind) (deadline : Option PlateTime)
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

def Part.item : Part → String
  | .wire => "redstone:dust" | .lever _ => "redstone:lever" | .lamp => "redstone:lamp"
  | .plate .wood _ => "redstone:wood_pressure_plate"
  | .plate .stone _ => "redstone:stone_pressure_plate"

def Part.source : Part → Bool
  | .lever on => on | .plate _ deadline => deadline.isSome | _ => false

def itemPart : String → Option Part
  | "redstone:dust" => some .wire | "redstone:lever" => some (.lever false)
  | "redstone:wood_pressure_plate" => some (.plate .wood none)
  | "redstone:stone_pressure_plate" => some (.plate .stone none)
  | "redstone:lamp" => some .lamp | _ => none

abbrev Key := Int × Int × Int
def key (p : Pos) : Key := (p.x,p.y,p.z)
def neighbors (p : Key) : List Key :=
  [(p.1+1,p.2.1,p.2.2),(p.1-1,p.2.1,p.2.2),(p.1,p.2.1,p.2.2+1),(p.1,p.2.1,p.2.2-1)]

abbrev Layout := Array (Pos × Part)
abbrev Board := Std.HashMap Key Part
abbrev Levels := Std.HashMap Key Nat

def index (parts : Layout) : Board :=
  parts.foldl (fun b (p,c) => b.insert (key p) c) ∅

def strength (levels : Levels) (p : Key) : Nat := levels.getD p 0

def peak (xs : List Key) (levels : Levels) : Nat :=
  xs.foldr (fun p best => max (strength levels p) best) 0

private theorem le_peak {n : Nat} (hn : 0 < n) (xs : List Key) (s : Levels) :
    n ≤ peak xs s ↔ ∃ q ∈ xs, n ≤ strength s q := by
  induction xs with
  | nil => simp [peak]; omega
  | cons x xs ih =>
    have m : n ≤ max (strength s x) (peak xs s) ↔ n ≤ strength s x ∨ n ≤ peak xs s := by omega
    simpa [peak] using m.trans (or_congr (Iff.rfl : n ≤ strength s x ↔ _) ih)

def sourceNear (b : Board) (p : Key) : Bool :=
  (neighbors p).any fun q => b[q]?.any Part.source

def transfer (external : Key → Bool) (b : Board) (old : Levels) : Levels :=
  b.map fun p part => match part with
    | .wire => if external p || sourceNear b p then 15 else (peak (neighbors p) old)-1
    | _ => 0

def round := transfer (fun _ => false)

def iterate (b : Board) : Nat → Levels
  | 0 => ∅
  | n+1 => round b (iterate b n)

inductive Path (b : Board) : Nat → Key → Prop where
  | start (wire : b[p]? = some .wire) (lever : sourceNear b p = true) : Path b 1 p
  | extend (wire : b[p]? = some .wire) (near : q ∈ neighbors p) (prev : Path b n q) :
      Path b (n+1) p

private theorem Path.endsWire (h : Path b n p) : b[p]? = some .wire := by cases h <;> assumption
private theorem Path.positive (h : Path b n p) : 0 < n := by cases h <;> omega

private theorem round_at (b : Board) (s : Levels) (p : Key) :
    strength (round b s) p =
      if b[p]? = some .wire then if sourceNear b p then 15 else (peak (neighbors p) s)-1 else 0 := by
  simp only [strength,round,transfer,Bool.false_or,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_map]
  cases h : b[p]? with
  | none => rfl
  | some a => cases a <;> rfl

theorem iterate_reaches (b : Board) (rounds : Nat) (p : Key) (n : Nat) (hn : 0 < n) :
    n ≤ strength (iterate b rounds) p ↔
      ∃ d, Path b d p ∧ d ≤ rounds ∧ n+d ≤ 16 := by
  induction rounds generalizing p n with
  | zero =>
    constructor
    · simp [iterate,strength] ; omega
    · rintro ⟨d,h,hd,_⟩
      have := h.positive
      omega
  | succ rounds ih =>
    simp only [iterate,round_at]
    by_cases wire : b[p]? = some .wire
    · simp only [wire,ite_true]
      by_cases src : sourceNear b p = true
      · simp [src]
        constructor
        · intro h; exact ⟨1,.start wire src,by omega,by omega⟩
        · rintro ⟨d,path,_,bd⟩
          have := path.positive
          omega
      · simp only [Bool.eq_false_iff.mpr src, Bool.false_eq_true, ite_false]
        constructor
        · intro h
          have bound : n+1 ≤ peak (neighbors p) (iterate b rounds) := by omega
          obtain ⟨q,near,level⟩ := (le_peak (by omega) _ _).mp bound
          obtain ⟨d,path,depth,power⟩ := (ih q (n+1) (by omega)).mp level
          exact ⟨d+1,.extend wire near path,by omega,by omega⟩
        · rintro ⟨d,path,depth,power⟩
          cases path with
          | start _ on => contradiction
          | @extend _ q d _ near prev =>
            have h := (ih q (n+1) (by omega)).mpr ⟨d,prev,by omega,by omega⟩
            have := (le_peak (by omega) _ _).mpr ⟨q,near,h⟩
            omega
    · simp only [wire,ite_false]
      constructor
      · omega
      · rintro ⟨_,path,_,_⟩
        exact False.elim (wire path.endsWire)

def supported (w : World) (p : Pos) : Bool :=
  !(w.get p).passable && w.get {p with y := p.y+1} == .air

def allSupported (parts : Layout) (w : World) : Bool :=
  parts.all fun (p,_) => supported w p

structure Circuit where
  parts : Layout := #[]
  board : Board := ∅
  levels : Levels := ∅
  checked : Option {w : World // allSupported parts w = true} := none
  hasPlates : Bool := false

  visibleParts : Layout := #[]

  detectorFeeds : Option (Std.HashSet Key) := none
  deriving Inhabited

def compile (parts : Layout) : Circuit :=
  let board := index parts
  ⟨parts, board, iterate board 15, none, parts.any (fun (_,v) => match v with | .plate .. => true | _ => false),parts,none⟩

theorem powered_iff (parts : Layout) (p : Pos) (n : Nat) (hn : 0 < n) :
    n ≤ strength (compile parts).levels (key p) ↔
      ∃ d, Path (index parts) d (key p) ∧ n+d ≤ 16 := by
  rw [compile,iterate_reaches _ _ _ _ hn]
  constructor
  · rintro ⟨d,h,_,bound⟩; exact ⟨d,h,bound⟩
  · rintro ⟨d,h,bound⟩; exact ⟨d,h,by omega,bound⟩

def Circuit.supports (c : Circuit) (w : World) : Bool :=
  match c.checked with
  | none => allSupported c.parts w
  | some prior => withPtrEq w prior.val (fun _ => allSupported c.parts w)
      (by intro eq; exact eq ▸ prior.property)

theorem Circuit.supports_eq (c : Circuit) (w : World) :
    c.supports w = allSupported c.parts w := by
  unfold Circuit.supports
  split <;> rfl

def Circuit.at? (c : Circuit) (p : Pos) := c.board[key p]?
def Circuit.power (c : Circuit) (p : Pos) : Nat := strength c.levels (key p)
theorem neighboring_source_powers_wire (parts : Layout) (wire : Pos)
    (atWire : (index parts)[key wire]? = some .wire)
    (active : sourceNear (index parts) (key wire) = true) :
    (compile parts).power wire = 15 := by
  change strength (round (index parts) (iterate (index parts) 14)) (key wire) = 15
  simp [round_at,atWire,active]

def Circuit.withFeeds (c : Circuit) (feeds : Option (Std.HashSet Key)) : Circuit :=
  match feeds with
  | none => if c.detectorFeeds.isNone then c else {c with detectorFeeds := none, levels := iterate c.board 15}
  | some keys => {c with detectorFeeds := feeds, levels := (15 : Nat).repeat (transfer keys.contains c.board) ∅}

def Circuit.lit (c : Circuit) (p : Pos) : Bool :=
  c.detectorFeeds.any (·.contains (key p)) || sourceNear c.board (key p) || peak (neighbors (key p)) c.levels > 0

theorem fixed (b : Board) (p : Key) :
    strength (round b (iterate b 15)) p = strength (iterate b 15) p := by
  change strength (iterate b 16) p = strength (iterate b 15) p
  have same (n : Nat) (hn : 0 < n) :
      n ≤ strength (iterate b 16) p ↔ n ≤ strength (iterate b 15) p := by
    rw [iterate_reaches _ _ _ _ hn, iterate_reaches _ _ _ _ hn]
    constructor <;> rintro ⟨d,h,_,bd⟩ <;> exact ⟨d,h,by omega,bd⟩
  by_cases different : strength (iterate b 16) p = strength (iterate b 15) p
  · exact different
  cases Nat.lt_or_gt_of_ne different with
  | inl lt =>
    have := (same _ (by omega)).mpr (Nat.le_refl (strength (iterate b 15) p))
    omega
  | inr gt =>
    have := (same _ (by omega)).mp (Nat.le_refl (strength (iterate b 16) p))
    omega

theorem lamp_iff (parts : Layout) (p : Pos) :
    (compile parts).lit p = true ↔ sourceNear (index parts) (key p) = true ∨
      ∃ q ∈ neighbors (key p), ∃ d, Path (index parts) d q ∧ d ≤ 15 := by
  change (sourceNear (index parts) (key p) || decide (0 < peak (neighbors (key p)) (iterate (index parts) 15))) = true ↔ _
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  apply or_congr Iff.rfl
  rw [show 0 < peak (neighbors (key p)) (iterate (index parts) 15) ↔
      1 ≤ peak (neighbors (key p)) (iterate (index parts) 15) by omega,le_peak (by decide)]
  constructor
  · rintro ⟨q,adj,h⟩
    obtain ⟨d,path,bd,_⟩ := (iterate_reaches _ _ _ _ (by decide)).mp h
    exact ⟨q,adj,d,path,bd⟩
  · rintro ⟨q,adj,d,path,bd⟩
    exact ⟨q,adj,(iterate_reaches _ _ _ _ (by decide)).mpr ⟨d,path,bd,by omega⟩⟩

def change (c : Circuit) (p : Pos) (part : Option Part) : Circuit :=
  let rest := c.parts.filter (fun (q,_) => q != p)
  (compile (match part with | some v => rest.push (p,v) | none => rest)).withFeeds c.detectorFeeds

end Voxel.Redstone
