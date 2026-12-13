import Voxel.Analysis

namespace Voxel

private def Action.worldWrites : Action → List Pos
  | .mine p | .place p _ => [p]
  | .craft => []

private def Rule.writeSites : Rule → List Pos
  | .actions as => as.flatMap Action.worldWrites
  | .seq first next => first.writeSites ++ next.writeSites
  | .ifStock _ _ yes no => yes.writeSites ++ no.writeSites

def Rule.writes (r : Rule) : List Pos := r.writeSites.eraseDups

private theorem step_frame (s : Game) (a : Action) (q : Pos) (h : q ∉ a.worldWrites) :
    (step s a).world.get q = s.world.get q := by
  cases a with
  | mine p =>
    have distinct : p ≠ q := Ne.symm (by simpa [Action.worldWrites] using h)
    simp only [step]
    split
    · exact World.get_set_of_ne _ _ _ _ distinct
    · rfl
  | place p b =>
    have distinct : p ≠ q := Ne.symm (by simpa [Action.worldWrites] using h)
    simp only [step]
    split
    · exact World.get_set_of_ne _ _ _ _ distinct
    · rfl
  | craft => simp only [step]; split <;> rfl

private theorem run_frame (s : Game) (as : List Action) (q : Pos)
    (h : q ∉ as.flatMap Action.worldWrites) : (run s as).world.get q = s.world.get q := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    exact (ih (step s a) h.2).trans (step_frame s a q h.1)

theorem Rule.exec_frame (r : Rule) (s : Game) (q : Pos) (h : q ∉ r.writes) :
    (r.exec s).world.get q = s.world.get q := by
  simp only [Rule.writes, List.mem_eraseDups] at h
  induction r generalizing s with
  | actions as => exact run_frame s as q h
  | seq first next ihFirst ihNext =>
    simp only [Rule.writeSites, List.mem_append, not_or] at h
    exact (ihNext (first.exec s) h.2).trans (ihFirst s h.1)
  | ifStock material n yes no ihYes ihNo =>
    simp only [Rule.writeSites, List.mem_append, not_or] at h
    simp only [Rule.exec]
    split
    · exact ihYes s h.1
    · exact ihNo s h.2

example : (Rule.ifStock .wood 1 (.actions [.craft, .mine ⟨1, 2, 3⟩])
    (.actions [.place ⟨-1, 0, 3⟩ .wood, .mine ⟨1, 2, 3⟩])).writes =
    [⟨1, 2, 3⟩, ⟨-1, 0, 3⟩] := by decide

end Voxel
