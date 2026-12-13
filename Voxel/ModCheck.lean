import Voxel.Mods
import Voxel.ModelCheck

namespace Voxel

private def modStep (mods : Array GameMod) (state : Option Session) (id : String) : Option Session := do
  let s ← state
  let m ← mods.find? (fun m => m.id == id)
  return m.apply s

def replayNativeMods (mods : Array GameMod) (s : Session) (trace : List String) : Option Session :=
  trace.foldl (modStep mods) (some s)

private def achieved (a : Achievement) : Option Session → Bool
  | none => false
  | some s => unlocked s.game a

def checkNativeMods (mods : Array GameMod) (s : Session) (goal : Achievement) (depth : Nat) :
    Option (List String) :=
  ModelCheck.search (modStep mods) (mods.toList.map GameMod.id) (achieved goal) depth (some s)

theorem checkNativeMods_sound {mods : Array GameMod} {s : Session} {goal : Achievement}
    {depth : Nat} {trace : List String} (h : checkNativeMods mods s goal depth = some trace) :
    trace.length ≤ depth ∧ ∃ final, replayNativeMods mods s trace = some final ∧ unlocked final.game goal = true := by
  obtain ⟨len, _, wins⟩ := ModelCheck.search_sound _ h
  refine ⟨len, ?_⟩
  change achieved goal (replayNativeMods mods s trace) = true at wins
  cases hs : replayNativeMods mods s trace with
  | none => simp [hs, achieved] at wins
  | some t => exact ⟨t,rfl, by simpa [hs, achieved] using wins⟩

private theorem fold_rejected (mods : Array GameMod) (trace : List String) :
    trace.foldl (modStep mods) none = none := by
  induction trace with
  | nil => rfl
  | cons id rest ih => exact ih

private theorem replay_ids {mods : Array GameMod} {trace : List String} {s t : Session}
    (ok : replayNativeMods mods s trace = some t) : ∀ id ∈ trace, id ∈ mods.toList.map GameMod.id := by
  induction trace generalizing s with
  | nil => simp
  | cons id rest ih =>
    cases found : mods.find? (fun m => m.id == id) with
    | none => simp [replayNativeMods, modStep, found, fold_rejected] at ok
    | some m =>
      have next : replayNativeMods mods (m.apply s) rest = some t := by
        simpa [replayNativeMods, modStep, found] using ok
      have member := Array.mem_of_find?_eq_some found
      have idEq : m.id = id := beq_iff_eq.mp (Array.find?_some (p := fun m : GameMod => m.id == id) found)
      have idIn : id ∈ mods.toList.map GameMod.id := List.mem_map.mpr ⟨m, by simpa using member, idEq⟩
      intro name memberOfTrace
      rcases List.mem_cons.mp memberOfTrace with rfl | later
      · exact idIn
      · exact ih next name later

theorem replayNativeMods_unknown {mods : Array GameMod} {s : Session} {trace : List String}
    {id : String} (used : id ∈ trace) (unknown : id ∉ mods.toList.map GameMod.id) :
    replayNativeMods mods s trace = none := by
  cases ok : replayNativeMods mods s trace with
  | none => rfl
  | some t => exact False.elim (unknown (replay_ids ok id used))

theorem checkNativeMods_complete {mods : Array GameMod} {s final : Session} {goal : Achievement}
    {depth : Nat} {trace : List String} (len : trace.length ≤ depth)
    (ok : replayNativeMods mods s trace = some final) (wins : unlocked final.game goal = true) :
    (checkNativeMods mods s goal depth).isSome = true := by
  apply ModelCheck.search_complete _ len (replay_ids ok)
  change achieved goal (replayNativeMods mods s trace) = true
  simpa [ok, achieved] using wins

end Voxel
