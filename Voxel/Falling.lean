import Voxel.Survival

namespace Voxel.Falling

def landing (w : World) (x z y : Int) : Int := Id.run do
  let mut t := y
  for _ in [:64] do
    if t-1 ≤ w.floorLevel || !(w.get ⟨x,t-1,z⟩).passable then break
    t := t-1
  return t

def moves (w : World) (p : Pos) : Array (Pos × Block) := Id.run do
  let mut world := w
  let mut out := #[]
  for i in [:64] do
    let q : Pos := {p with y := p.y+i}
    let b := world.get q
    if !b.falls then
      if i == 0 then continue else break
    let t := landing world p.x p.z q.y
    if t < q.y then
      let edits := #[(q,Block.air),({q with y := t},b)]
      world := edits.foldl (fun w (c,v) => w.set c v) world
      out := out ++ edits
  return out

def settle (s : Session) (p : Pos) : Session :=
  let edits := moves s.game.world p
  if edits.isEmpty then s else
    let w := edits.foldl (fun world (q,b) => world.set q b) s.game.world
    if canStand w s.player && Physics.canOccupy w (Survival.body s) then
      {s with game := {s.game with world := w}, groundRevision := s.groundRevision+1}
    else {s with fallQueue := p :: s.fallQueue}

def tick (s : Session) : Session :=
  if s.fallQueue.isEmpty then s else
    s.fallQueue.foldl settle {s with fallQueue := []}

private theorem settle_safe (s : Session) (p : Pos) (hs : s.WellFormed) : (settle s p).WellFormed := by
  unfold settle
  dsimp only
  split
  · exact hs
  · split
    · rename_i safe
      have good := Bool.and_eq_true_iff.mp safe
      refine ⟨?_,good.1,hs.slotValid,hs.aimMin,hs.aimMax⟩
      rw [← Array.foldl_toList]
      apply List.foldlRecOn
      · exact hs.addressed
      · intros; apply World.WellAddressed.set; assumption
    · exact ⟨hs.addressed,hs.standing,hs.slotValid,hs.aimMin,hs.aimMax⟩

theorem tick_safe (s : Session) (hs : s.WellFormed) : (tick s).WellFormed := by
  unfold tick
  split
  · exact hs
  · apply List.foldlRecOn
    · exact ⟨hs.addressed,hs.standing,hs.slotValid,hs.aimMin,hs.aimMax⟩
    · intros; apply settle_safe; assumption

end Voxel.Falling
