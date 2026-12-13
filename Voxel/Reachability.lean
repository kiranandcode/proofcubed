import Voxel.PersistenceProofs

namespace Voxel

structure Session.WellFormed (s : Session) : Prop where
  addressed : s.game.world.WellAddressed
  standing : canStand s.game.world s.player = true
  slotValid : s.slot < materials.size
  aimMin : -1 ≤ s.aim
  aimMax : s.aim ≤ 2

theorem initial_wellFormed : ({} : Session).WellFormed :=
  ⟨World.wellAddressed_empty, by
    change canStand World.empty ⟨4, surface 4 3 + 1, 3⟩ = true
    simp only [canStand, World.get_empty]
    decide, by decide, by decide, by decide⟩

theorem walk_wellFormed (s : Session) (h : s.WellFormed) (d : Direction) :
    (walk s d).WellFormed := by
  unfold walk
  dsimp only [Id.run, pure]
  split
  · rename_i p he
    constructor
    · exact h.addressed
    · split at he
      · exact landing_safe he
      · split at he
        · exact landing_safe he
        · cases he
    · exact h.slotValid
    · exact h.aimMin
    · exact h.aimMax
  · exact ⟨h.addressed, h.standing, h.slotValid, h.aimMin, h.aimMax⟩

private theorem target_ne_column (s : Session) (y : Int) :
    s.target ≠ { s.player with y := y } := by
  cases hf : s.facing <;> simp [Session.target, hf, Direction.advance, Pos.mk.injEq] <;> omega

private theorem stand_set_target (s : Session) (b : Block) :
    canStand (s.game.world.set s.target b) s.player = canStand s.game.world s.player := by
  have body : s.target ≠ s.player := target_ne_column s s.player.y
  simp [canStand, World.get_set_of_ne _ _ _ _ body,
    World.get_set_of_ne _ _ _ _ (target_ne_column s (s.player.y + 1)),
    World.get_set_of_ne _ _ _ _ (target_ne_column s (s.player.y - 1))]

private theorem craft_world (s : Game) : (step s .craft).world = s.world := by
  simp only [step]
  split <;> rfl

private theorem pair_world (s : Game) : (craftPair.exec s).world = s.world := by
  simp only [craftPair, Rule.exec]
  split <;> simp [run, craft_world]

private theorem interact_wellFormed (s : Session) (h : s.WellFormed) (a : Action)
    (targeted : match a with | .mine p | .place p _ => p = s.target | .craft => True) :
    (interact s a).WellFormed := by
  refine ⟨wellAddressed_step h.addressed a, ?_, h.slotValid, h.aimMin, h.aimMax⟩
  change canStand (step s.game a).world s.player = true
  cases a with
  | craft => rw [craft_world]; exact h.standing
  | mine p =>
    subst p
    simp only [step]
    split <;> simp [stand_set_target, h.standing]
  | place p b =>
    subst p
    simp only [step]
    split <;> simp [stand_set_target, h.standing]

theorem command_wellFormed (s : Session) (h : s.WellFormed) (input : String) :
    (command s input).WellFormed := by
  unfold command
  split
  all_goals first
    | exact walk_wellFormed s h _
    | exact h
    | apply interact_wellFormed s h _ <;> first | rfl | trivial
    | (let back := walk_wellFormed s h s.facing.right.right
       exact ⟨back.addressed, back.standing, back.slotValid, back.aimMin, back.aimMax⟩)
    | exact ⟨h.addressed, h.standing, h.slotValid, h.aimMin, h.aimMax⟩
    | skip
  case h_10 =>
    refine ⟨h.addressed, h.standing, h.slotValid, ?_, ?_⟩
    · change -1 ≤ min 2 (s.aim + 1)
      have := h.aimMin
      omega
    · exact Int.min_le_left _ _
  case h_11 =>
    refine ⟨h.addressed, h.standing, h.slotValid, ?_, ?_⟩
    · exact Int.le_max_left _ _
    · change max (-1) (s.aim - 1) ≤ 2
      have := h.aimMax
      omega
  case h_15 =>
    refine ⟨?_, ?_, h.slotValid, h.aimMin, h.aimMax⟩
    · change (craftPair.exec s.game).world.WellAddressed
      rw [pair_world]
      exact h.addressed
    · change canStand (craftPair.exec s.game).world s.player = true
      rw [pair_world]
      exact h.standing
  split
  · split
    · exact ⟨h.addressed, h.standing, by simp_all; omega, h.aimMin, h.aimMax⟩
    · exact h
  · exact h

theorem commands_wellFormed (s : Session) (h : s.WellFormed) (inputs : List String) :
    (inputs.foldl command s).WellFormed := by
  induction inputs generalizing s with
  | nil => exact h
  | cons input rest ih => exact ih _ (command_wellFormed s h input)

theorem Session.WellFormed.save_restore {s : Session} (h : s.WellFormed) :
    ∃ loaded, s.save.restore = .ok loaded ∧ ∀ p, loaded.game.world.get p = s.game.world.get p := by
  let w := s.save.edits.foldl (fun w (q,b) => w.set q b) (World.generated s.save.generator)
  have stand : canStand w s.player = true := by
    simpa only [w, canStand, Session.replay_save_get s h.addressed] using h.standing
  have hv : s.save.version = 1 := rfl
  have hp : s.save.player = s.player := rfl
  have hn : s.save.slot = s.slot := rfl
  have ha : s.save.aim = s.aim := rfl
  have good : (!canStand w s.save.player || s.save.slot ≥ materials.size ||
        s.save.aim < -1 || s.save.aim > 2) = false := by
    simp [hp, hn, ha, stand, h.slotValid, h.aimMin, h.aimMax]
  change ∃ loaded, s.save.restore = .ok loaded ∧ _
  cases hr : s.save.restore with
  | error err =>
    unfold Save.restore at hr
    split at hr
    · rename_i bad
      simp [hv] at bad
    · dsimp only at hr
      split at hr
      · rename_i bad
        exact False.elim (Bool.noConfusion (good.symm.trans bad))
      · cases hr
  | ok loaded => exact ⟨loaded, rfl, s.save_restore_get loaded h.addressed hr⟩

theorem reachable_save_restore (inputs : List String) :
    let s := inputs.foldl command ({} : Session)
    ∃ loaded, s.save.restore = .ok loaded ∧ ∀ p, loaded.game.world.get p = s.game.world.get p := by
  exact (commands_wellFormed _ initial_wellFormed inputs).save_restore

end Voxel
