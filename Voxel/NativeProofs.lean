import Voxel.Mods
import Voxel.Play

namespace Voxel

theorem Rule.exec_wellAddressed (r : Rule) {s : Game} (h : s.world.WellAddressed) :
    (r.exec s).world.WellAddressed := by
  induction r generalizing s with
  | actions as => exact wellAddressed_run h as
  | seq first next ihFirst ihNext => exact ihNext (ihFirst h)
  | ifStock b n yes no ihYes ihNo =>
    simp only [Rule.exec]
    split
    · exact ihYes h
    · exact ihNo h

private theorem commitStock_wellFormed (s next : Session) (hs : s.WellFormed) (hn : next.WellFormed) :
    (commitStock s next).WellFormed := by
  unfold commitStock
  split
  · exact ⟨hs.addressed, hs.standing, hs.slotValid, hs.aimMin, hs.aimMax⟩
  · exact ⟨hn.addressed, hn.standing, hn.slotValid, hn.aimMin, hn.aimMax⟩

theorem GameMod.apply_game (m : GameMod) (s : Session) :
    let g := m.rule.exec s.game
    (m.apply s).game = if s.permitsRule g.world &&
        (Workbench.projectCounts s (m.candidate s g)).isSome then g else s.game := by
  unfold GameMod.apply
  rw [GameMod.optimized_correct]
  dsimp only
  split
  · rename_i safe
    unfold commitStock
    split <;> simp_all [GameMod.candidate]
  · rename_i denied
    simp [denied]

theorem GameMod.apply_frame (m : GameMod) (s : Session) (p : Pos) (h : p ∉ m.rule.writes) :
    (m.apply s).game.world.get p = s.game.world.get p := by
  rw [GameMod.apply_game]
  split
  · exact m.rule.exec_frame s.game p h
  · rfl

theorem GameMod.apply_wellFormed (m : GameMod) (s : Session) (h : s.WellFormed) :
    (m.apply s).WellFormed := by
  unfold GameMod.apply
  rw [GameMod.optimized_correct]
  dsimp only
  split
  · rename_i safe
    apply commitStock_wellFormed _ _ h
    simp [Session.permitsRule] at safe
    exact ⟨m.rule.exec_wellAddressed h.addressed, safe.1.1, h.slotValid, h.aimMin, h.aimMax⟩
  · exact ⟨h.addressed, h.standing, h.slotValid, h.aimMin, h.aimMax⟩

inductive NativeInput where
  | play (op : String) (yaw pitch : Int)
  | mod (recipe : GameMod)

def NativeInput.apply (s : Session) : NativeInput → Session
  | .play op yaw pitch =>
    let next := playCommand s op yaw pitch
    if op == "craft" || op == "pair" then commitStock s next else next
  | .mod m => m.apply s

theorem native_wellFormed (events : List NativeInput) (s : Session) (h : s.WellFormed) :
    (events.foldl NativeInput.apply s).WellFormed := by
  induction events generalizing s with
  | nil => exact h
  | cons input rest ih =>
    apply ih
    cases input with
    | play op yaw pitch =>
      simp only [NativeInput.apply]
      split
      · exact commitStock_wellFormed _ _ h (playCommand_wellFormed s h op yaw pitch)
      · exact playCommand_wellFormed s h op yaw pitch
    | mod m => exact m.apply_wellFormed s h

theorem Save.restore_wellFormed (v : Save) (s : Session) (loaded : v.restore = .ok s) :
    s.WellFormed := by
  have validEdits (edits : List (Pos × Block)) (w : World) (h : w.WellAddressed) :
      (edits.foldl (fun w (p,b) => w.set p b) w).WellAddressed := by
    induction edits generalizing w with
    | nil => exact h
    | cons e es ih => exact ih _ (h.set e.1 e.2)
  unfold Save.restore at loaded
  split at loaded
  · cases loaded
  · dsimp only at loaded
    split at loaded
    · cases loaded
    · rename_i safe
      cases loaded
      simp at safe
      refine ⟨?_, safe.1.1.1, safe.1.1.2, safe.1.2, safe.2⟩
      rw [← Array.foldl_toList]
      exact validEdits _ _ World.wellAddressed_empty

theorem loaded_native_save_restore (v : Save) (s : Session) (loaded : v.restore = .ok s)
    (events : List NativeInput) :
    let final := events.foldl NativeInput.apply s
    ∃ next, final.save.restore = .ok next ∧ ∀ p, next.game.world.get p = final.game.world.get p :=
  (native_wellFormed events s (v.restore_wellFormed s loaded)).save_restore

theorem native_reachable_save_restore (events : List NativeInput) :
    let s := events.foldl NativeInput.apply ({} : Session)
    ∃ loaded, s.save.restore = .ok loaded ∧ ∀ p, loaded.game.world.get p = s.game.world.get p :=
  (native_wellFormed events _ initial_wellFormed).save_restore

end Voxel
