import Voxel.LavaFlow
import Lean.Data.Json.FromToJson.Basic

namespace Voxel.Lava

def delay : Nat := 30

structure Schedule where
  jobs : Flow.Queue := {}
  contacts : List Pos := []
  rng : Nat := 0x5deece66d
  deriving Inhabited

structure Snapshot where
  pending : Array (Pos × Nat)
  contacts : List Pos
  rng : Nat
  active : Option (Array Pos) := none
  deriving Inhabited

def Schedule.snapshot (s : Schedule) : Snapshot :=
  ⟨s.jobs.toArray.zip s.jobs.delays,s.contacts,s.rng,some s.jobs.active.points⟩

def Snapshot.restore (v : Snapshot) : Schedule :=
  let jobs := Flow.Queue.restore (v.pending.map Prod.fst) (some (v.pending.map Prod.snd)) v.active
  ⟨jobs,v.contacts,v.rng⟩

def Snapshot.valid (v : Snapshot) : Bool := Id.run do
  let mut prev := 0
  let mut seen : Std.HashSet Flow.Key := ∅
  for (p,d) in v.pending do
    if d < prev || d > delay || seen.contains (p.x,p.y,p.z) then return false
    seen := seen.insert (p.x,p.y,p.z)
    prev := d
  return v.rng < 2^48

private def enqueue (q : Flow.Queue) (p : Pos) := q.offerAt p (q.clock+delay)

def Schedule.generated (s : Schedule) (w : World) (cells : List Pos) : Schedule := Id.run do
  let mut jobs := s.jobs
  for p in cells do
    if (w.get p).isLava && w.get p != .lava && !w.betaStill.contains (p.x,p.y,p.z) then
      jobs := {(enqueue jobs p) with active := jobs.active.wake p}
    else
      jobs := {jobs with active := jobs.active.sleep p}
  return {s with jobs}

theorem enqueue_deadline (q : Flow.Queue) (p : Pos) :
    (enqueue q p).seen[(p.x,p.y,p.z)]? = some (q.seen.getD (p.x,p.y,p.z) (q.clock+30)) := by
  simp [enqueue,Flow.Queue.offerAt,delay,Flow.key]
  split <;> simp_all [Std.HashMap.getD_eq_getD_getElem?]

def Schedule.notify (s : Schedule) (w : World) (p : Pos) : Schedule := Id.run do
  let mut s := s
  for q in p :: Flow.below p :: Flow.above p :: Flow.sides p do
    let b := w.get q
    if b.isLava then
      let jobs := {(enqueue s.jobs q) with active := s.jobs.active.wake q}
      let contacts := if cooled w q b != b && !s.contacts.contains q then q :: s.contacts else s.contacts
      s := {s with jobs,contacts}
    else
      s := {s with jobs := {s.jobs with active := s.jobs.active.sleep q}}
  return s

def seed (w : World) : Schedule := Id.run do
  let mut s : Schedule := {}
  for (k,c) in w.chunks do
    for (i,_) in c do
      let p : Pos := ⟨16*k.1+i%16,16*k.2.1+i/16%16,16*k.2.2+i/256⟩
      s := s.notify w p
  return s

def draw (s : Schedule) : Nat × Schedule :=
  let bits := (s.rng*0x5deece66d+11)%2^48
  (bits/2^46,{s with rng := bits})

end Voxel.Lava
