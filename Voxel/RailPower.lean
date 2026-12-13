import Voxel.Rails
import Voxel.Redstone

namespace Voxel.RailPower
open Rails

def direct (c : Redstone.Circuit) (p : Pos) :=
  c.lit {p with y := p.y-1}

def acceleratorFeed (c : Redstone.Circuit) (p : Pos) :=
  c.detectorFeeds.any (·.contains (key p)) || direct c p

def line (t : Layout) (c : Redstone.Circuit) (d : Dir) (p : Pos) : Nat → Bool
  | 0 => t.isPoweredRail p && acceleratorFeed c p
  | n+1 => t.isPoweredRail p && (acceleratorFeed c p ||
    (linked t p d && line t c d (target t p d) n))

def live (t : Layout) (c : Redstone.Circuit) (p : Pos) : Bool :=
  let ends := ports t p
  line t c ends.1 p 8 || line t c ends.2 p 8

def energized (t : Layout) (c : Redstone.Circuit) (p : Pos) : Bool :=
  if t.powerBytes.contains (key p) then t.charged.contains (key p)
  else (t.isPoweredRail p && t.charged.contains (key p)) || live t c p

theorem imported_bit (t : Layout) (c : Redstone.Circuit) (p : Pos)
    (h : t.powerBytes.contains (key p) = true) :
    energized t c p = t.charged.contains (key p) := by simp [energized,h]

def neighbors (p : Pos) : Array Pos :=
  #[{p with x := p.x-1},{p with x := p.x+1},{p with y := p.y-1},
    {p with y := p.y+1},{p with z := p.z-1},{p with z := p.z+1}]

private def metadataFeed (c : Redstone.Circuit) (p : Pos) : Bool :=
  acceleratorFeed c p || (#[p,{p with y := p.y+1}]).any fun receiver =>
    (neighbors receiver).any fun q =>
      (c.at? q).any Redstone.Part.source || (c.at? {q with y := q.y-1}).any Redstone.Part.source

private def along (t : Layout) (c : Redstone.Circuit) (p : Pos) (d : Dir) : Nat → Bool
  | 0 => false
  | n+1 =>
    let q := d.move p
    let lit := fun q => t.isPoweredRail q && hasPort (ports t q) d && energized t c q &&
      (metadataFeed c q || along t c q d n)
    if gradeUp t p == some d then lit {q with y := q.y+1}
    else lit q || lit {q with y := q.y-1}

def supplied (t : Layout) (c : Redstone.Circuit) (p : Pos) :=
  let (a,b) := ports t p
  metadataFeed c p || along t c p a 8 || along t c p b 8

private def transition (t : Layout) (c : Redstone.Circuit) (p : Pos) : Option (Layout × List Pos) :=
  let k := key p
  if !t.powerBytes.contains k then none else
  let on := supplied t c p
  if on == t.charged.contains k then none else
  let out := {t with charged := if on then t.charged.insert k else t.charged.erase k}
  let origins := [p,{p with y := p.y-1}] ++ (if (gradeUp t p).isSome then [{p with y := p.y+1}] else [])
  some (out, origins.flatMap (fun q => (neighbors q).toList))

private partial def dispatch (t : Layout) (c : Redstone.Circuit) : List Pos → Layout
  | [] => t
  | p :: pending =>
    match transition t c p with
    | none => dispatch t c pending
    | some (next,callbacks) => dispatch next c (callbacks ++ pending)

def receive (t : Layout) (c : Redstone.Circuit) (p : Pos) : Layout :=
  match transition t c p with
  | none => t
  | some (next,callbacks) => dispatch next c callbacks

theorem stable_receive (t : Layout) (c : Redstone.Circuit) (p : Pos)
    (same : supplied t c p = t.charged.contains (key p)) : receive t c p = t := by
  by_cases tracked : t.powerBytes.contains (key p) <;> simp [receive,transition,tracked,same]

def blockChanged (t : Layout) (c : Redstone.Circuit) (p : Pos) : Layout :=
  if t.powerBytes.isEmpty then t else (neighbors p).foldl (receive · c ·) t

def circuitChanged (t : Layout) (old next : Redstone.Circuit) : Layout := Id.run do
  if t.powerBytes.isEmpty then return t
  let mut out := t
  for k in old.board.keys ++ (next.board.keys.filter fun k => !old.board.contains k) do
    let a := old.board[k]?
    let b := next.board[k]?
    let edge := a.any Redstone.Part.source != b.any Redstone.Part.source
    let dust := old.levels.getD k 0 != next.levels.getD k 0
    if a.isSome != b.isSome || edge || dust then
      let support := pos k
      let cell := {support with y := support.y+1}
      out := blockChanged out next cell
      if edge then out := blockChanged out next support
      if dust then
        for q in neighbors cell do out := blockChanged out next q
  return out

inductive Path (t : Layout) (c : Redstone.Circuit) (d : Dir) : Nat → Pos → Prop where
  | terminal (rail : t.isPoweredRail p = true) (feed : acceleratorFeed c p = true) : Path t c d 0 p
  | link (rail : t.isPoweredRail p = true) (joins : linked t p d = true)
      (next : Path t c d n (target t p d)) : Path t c d (n+1) p

theorem line_iff (t : Layout) (c : Redstone.Circuit) (d : Dir) (p : Pos) (n : Nat) :
    line t c d p n = true ↔ ∃ k ≤ n, Path t c d k p := by
  induction n generalizing p with
  | zero =>
    simp only [line,Bool.and_eq_true]
    constructor
    · rintro ⟨rail,src⟩; exact ⟨0,by omega,.terminal rail src⟩
    · rintro ⟨k,h,path⟩
      have : k = 0 := by omega
      subst k; cases path with | terminal rail src => exact ⟨rail,src⟩
  | succ n ih =>
    simp only [line,Bool.and_eq_true,Bool.or_eq_true,ih]
    constructor
    · rintro ⟨rail,src|⟨joins,k,bd,path⟩⟩
      · exact ⟨0,by omega,.terminal rail src⟩
      · exact ⟨k+1,by omega,.link rail joins path⟩
    · rintro ⟨k,bd,path⟩
      cases path with
      | terminal rail src => exact ⟨rail,Or.inl src⟩
      | link rail joins next => exact ⟨rail,Or.inr ⟨joins,_,by omega,next⟩⟩

theorem live_iff (t : Layout) (c : Redstone.Circuit) (p : Pos) :
    live t c p = true ↔ ∃ d ∈ [(ports t p).1,(ports t p).2], ∃ k ≤ 8, Path t c d k p := by
  simp [live,line_iff]

private theorem wire_needs_source {b : Redstone.Board} {n : Nat} {p : Redstone.Key}
    (h : Redstone.Path b n p) : ∃ k : Redstone.Key, b[k]?.any Redstone.Part.source = true := by
  induction h with
  | start _ on =>
    obtain ⟨q,_,hot⟩ := List.any_eq_true.mp on
    exact ⟨q,hot⟩
  | extend _ _ _ ih => exact ih

private theorem path_needs_source {t : Layout} {parts : Redstone.Layout} {p : Pos} {d : Dir} {n : Nat}
    (path : Path t (Redstone.compile parts) d n p) :
    ∃ k : Redstone.Key, (Redstone.index parts)[k]?.any Redstone.Part.source = true := by
  induction path with
  | terminal rail feed =>
    rcases (Redstone.lamp_iff parts _).mp feed with localSource | ⟨q,_,_,route,_⟩
    · obtain ⟨q,_,on⟩ := List.any_eq_true.mp localSource
      exact ⟨q,on⟩
    · exact wire_needs_source route
  | link _ _ _ ih => exact ih

theorem live_needs_source (t : Layout) (parts : Redstone.Layout) (p : Pos)
    (active : live t (Redstone.compile parts) p = true) :
    ∃ k : Redstone.Key, (Redstone.index parts)[k]?.any Redstone.Part.source = true := by
  obtain ⟨d,_,k,_,path⟩ := (live_iff _ _ _).mp active
  exact path_needs_source path

def pulse (clock : Nat) : Bool := clock % 5 == 0 || clock % 5 == 2

def brake (speed : Int) : Int :=
  if speed.natAbs < 12 then 0 else Int.ofNat ((48*speed.natAbs+50)/100)*speed.sign

private def drag (speed : Int) : Int := Int.ofNat ((96*speed.natAbs+50)/100)*speed.sign

def boost (speed launch : Int) : Int :=
  if speed.natAbs ≤ 4 then (if launch == 0 then speed else launch)
  else max (-160) (min 160 (speed+24*speed.sign))

def launchSpeed (t : Layout) (w : World) (c : Cart) : Int :=
  let behind := !(w.get (c.entry.move c.cell)).passable
  let ahead := !(w.get ((c.exit t).move c.cell)).passable
  if (gradeUp t c.cell).isSome then 0 else if behind && !ahead then 8 else if ahead && !behind then -8 else 0

def speed (t : Layout) (board : Redstone.Circuit) (w : World) (c : Cart) (gas : Int)
    (clock : Nat := 0) : Int :=
  if live t board c.cell then

    let sample := max (-100) (min 100 c.speed)
    let input := engineSpeed t {c with speed := sample} gas - sample + (if gas == 0 then sample.sign else 0)
    let rolling := max (-160) (min 160 (c.speed+input))
    if pulse clock then boost (drag rolling) (launchSpeed t w c) else rolling
  else if pulse clock then brake c.speed else c.speed

def drive (t : Layout) (board : Redstone.Circuit) (w : World) (occupied : Cart → Bool)
    (c : Cart) (gas : Int) (clock : Nat := 0) : Cart :=
  if t.isPoweredRail c.cell then driveAtSpeed t w occupied c (speed t board w c gas clock)
  else Rails.drive t w occupied c gas

theorem drive_clear (t : Layout) (board : Redstone.Circuit) (w : World)
    (occ : Cart → Bool) (c : Cart) (gas : Int) (clock : Nat) (h : fits t w c = true) :
    fits t w (drive t board w occ c gas clock) = true := by
  unfold drive
  split
  · apply driveAtSpeed_clear; exact h
  · apply Rails.drive_clear; exact h

theorem drive_linked (t : Layout) (board : Redstone.Circuit) (w : World)
    (occ : Cart → Bool) (c : Cart) (gas : Int) (clock : Nat) (h : (drive t board w occ c gas clock).cell ≠ c.cell) :
    ∃ d, linked t c.cell d = true ∧ (drive t board w occ c gas clock).cell = target t c.cell d := by
  unfold drive at *
  split at h <;> rename_i hh
  · simp only [hh,ite_true]
    exact driveAtSpeed_linked _ _ _ _ _ h
  · simp only [hh]
    exact Rails.drive_linked _ _ _ _ _ h

theorem brake_decreases (v : Int) (moving : v ≠ 0) : (brake v).natAbs < v.natAbs := by
  unfold brake
  split
  · have := Int.natAbs_pos.mpr moving
    simpa using this
  · have sign : v.sign.natAbs = 1 := by cases v <;> simp_all [Int.sign]; split <;> simp_all
    simp [Int.natAbs_mul,sign]
    omega

theorem unpowered_brakes (t : Layout) (board : Redstone.Circuit) (w : World) (c : Cart) (gas : Int)
    (clock : Nat) (tick : pulse clock = true) (off : live t board c.cell = false) :
    speed t board w c gas clock = brake c.speed := by simp [speed,off,tick]

end Voxel.RailPower
