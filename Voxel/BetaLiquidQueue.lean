import Voxel.Pos

namespace Voxel.BetaLiquidQueue

structure Entry where
  pos : Pos
  lava : Bool
  due : Nat
  deriving Inhabited, BEq, Repr

structure Queue where
  time : Nat := 0
  pending : List Entry := []
  deriving Inhabited, BEq, Repr

def insert (job : Entry) : List Entry → List Entry
  | [] => [job]
  | first :: rest =>
    if job.due < first.due then job :: first :: rest else first :: insert job rest

def offer (q : Queue) (p : Pos) (lava : Bool) : Queue :=
  if q.pending.any (fun e => e.pos == p && e.lava == lava) then q else
    {q with pending := insert ⟨p,lava,q.time + (if lava then 30 else 5)⟩ q.pending}

def Queue.valid (q : Queue) : Bool := Id.run do
  let mut prev := 0
  let mut seen : Std.HashSet (Int × Int × Int × Bool) := ∅
  for job in q.pending do
    let p := job.pos
    let key := (p.x,p.y,p.z,job.lava)
    if p.y < 0 || p.y ≥ 128 || job.due < prev || job.due > q.time + (if job.lava then 30 else 5) ||
        seen.contains key then return false
    seen := seen.insert key
    prev := job.due
  return true

theorem duplicate_keeps_deadline (q : Queue) (p : Pos) (lava : Bool)
    (h : q.pending.any (fun e => e.pos == p && e.lava == lava) = true) :
    offer q p lava = q := by simp [offer,h]

theorem equal_deadline_fifo (a b : Entry) (tail : List Entry) (h : a.due = b.due) :
    insert b (a :: tail) = a :: insert b tail := by simp [insert,h]

end Voxel.BetaLiquidQueue
