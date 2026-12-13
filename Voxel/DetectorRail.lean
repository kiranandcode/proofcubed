import Voxel.CartMotion

namespace Voxel.DetectorRail
open Rails

abbrev neighbors := RailPower.neighbors

private def floorOf (p : Pos) := {p with y := p.y-1}

def weak (t : Layout) (p : Pos) (_side : Nat) := t.detectorActive p
def strong (t : Layout) (p : Pos) (side : Nat) := t.detectorActive p && side == 1

def syncPower (t : Layout) (board : Redstone.Circuit) : Redstone.Circuit := Id.run do
  if t.detectorOn.isEmpty then return board.withFeeds none
  let mut feeds : Std.HashSet Redstone.Key := ∅
  for k in t.detectorOn do
    let p := pos k
    for source in #[p,floorOf p] do
      for q in neighbors source do feeds := feeds.insert (key (floorOf q))
  return board.withFeeds (some feeds)

inductive Event where
  | metadata (p : Pos) (value : Nat)
  | mark (p : Pos)
  | fanout (p : Pos)
  | notify (p : Pos)
  | dirty (p : Pos)
  | schedule (p : Pos) (delay : Nat)
  deriving Inhabited, BEq, Repr

structure Update where
  rails : Layout
  circuit : Redstone.Circuit
  events : Array Event := #[]
  deriving Inhabited

def entityClock (frame : Nat) := ((frame*2+119999)/5)%24000
def blockClock (frame : Nat) := (frame*2/5)%24000

theorem strong_only_up (t : Layout) (p : Pos) (side : Nat) :
    strong t p side = true ↔ t.detectorActive p = true ∧ side = 1 := by
  simp [strong]

def occupied (p : Pos) (m : CartKinematics) : Bool :=
  let x := p.x.toInt64.toFloat
  let y := p.y.toInt64.toFloat
  let z := p.z.toInt64.toFloat
  (CartMotion.bounds m).overlaps ⟨x+0.125,x+0.875,y,y+0.25,z+0.125,z+0.875⟩

private def changeSignal (u : Update) (p : Pos) (on : Bool) : Update := Id.run do
  let keySet := u.rails.detectorOn
  let rails := {u.rails with detectorOn := if on then keySet.insert (key p) else keySet.erase (key p)}
  let circuit := syncPower rails u.circuit
  let mut resolved := RailPower.circuitChanged rails u.circuit circuit
  let mut events := u.events.push (.metadata p ((RailLogic.shapeAt rails p).val + if on then 8 else 0))
  let nearby := neighbors p ++ neighbors (floorOf p)
  for q in nearby do
    if resolved.has q && RailLogic.junction resolved q then
      resolved := RailLogic.refresh resolved q (RailPower.direct circuit q) false
    resolved := RailPower.receive resolved circuit q
    events := events.push (.notify q)
  return ⟨resolved,circuit,events.push (.dirty p)⟩

private def rescan (u : Update) (p : Pos) (now : Nat) (boxes : Array CartKinematics) : Update :=
  let on := boxes.any (occupied p)
  let next := if u.rails.detectorActive p == on then u else changeSignal u p on
  let jobs := next.rails.detectorTicks
  if on && !jobs.any (·.1 == key p) then
    {next with rails := {next.rails with detectorTicks := jobs.push (key p,(now+20)%24000)},
               events := next.events.push (.schedule p 20)}
  else next

def contact (u : Update) (p : Pos) (now : Nat) (boxes : Array CartKinematics) : Update :=
  if u.rails.isDetectorRail p && !u.rails.detectorActive p then rescan u p now boxes else u

def recheck (u : Update) (p : Pos) (now : Nat) (boxes : Array CartKinematics) : Update :=
  if u.rails.detectorActive p then rescan u p now boxes else u

theorem active_contact_holds (u : Update) (p : Pos) (now : Nat) (boxes : Array CartKinematics)
    (h : u.rails.detectorActive p = true) : contact u p now boxes = u := by simp [contact,h]

theorem inactive_recheck_holds (u : Update) (p : Pos) (now : Nat) (boxes : Array CartKinematics)
    (h : u.rails.detectorActive p = false) : recheck u p now boxes = u := by simp [recheck,h]

def moved (u : Update) (m : CartKinematics) (now : Nat) (boxes : Array CartKinematics) : Update :=
  if u.rails.detectors.isEmpty then u else
  (CartMotion.bounds m).cells.foldl (fun state p => contact state p now boxes) u

def scheduled (u : Update) (now : Nat) (boxes : Array CartKinematics) : Update :=
  let (ready,pending) := u.rails.detectorTicks.partition (fun (_,due) => (now+24000-due)%24000 < 12000)
  ready.foldl (fun state (k,_) => recheck state (pos k) now boxes)
    {u with rails := {u.rails with detectorTicks := pending}}

end Voxel.DetectorRail
