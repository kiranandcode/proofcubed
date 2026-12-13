import Voxel.Survival

namespace Voxel
open Physics

theorem Creatures.encounter_separated (w : World) (t : Nat) (home : Pos) (old player : Body)
    (yaw : Int) (s : Creatures.State) (mob : Creatures.Creature) (seated : Bool)
    (live : (Creatures.encounter w t home old player yaw s seated).state.mob = some mob) :
    Contact.overlap (Creatures.encounter w t home old player yaw s seated).player mob.body = false := by
  cases hm : (Creatures.encounterTick w t home player s seated).state.mob with
  | none => simp [Creatures.encounter, hm] at live
  | some m =>
    let contacts := Contact.resolve w old ((s.mob.map Creatures.Creature.body).getD m.body) player m.body
    cases hp : contacts.2 with
    | none =>
      simp only [Creatures.encounter, hm, show Contact.resolve w old
        ((s.mob.map Creatures.Creature.body).getD m.body) player m.body = contacts from rfl, hp] at live
      contradiction
    | some other =>
      have sep := (Contact.resolve_separated _ _ _ _ _ _ hp).1
      change Contact.overlap contacts.1 other = false at sep
      simp only [Creatures.encounter, hm, show Contact.resolve w old
        ((s.mob.map Creatures.Creature.body).getD m.body) player m.body = contacts from rfl, hp,
        Option.some.injEq] at live ⊢
      subst mob
      split <;> exact sep

theorem Survival.tick_separated (s : Session) (i : Input) (mob : Creatures.Creature)
    (alive : s.health ≠ 0) (live : (Survival.tick s i).creatures.mob = some mob) :
    Contact.overlap (Survival.body (Survival.tick s i)) mob.body = false := by
  have same : ((Survival.tick s i).body, (Survival.tick s i).creatures) =
      (some (Survival.motion s i).2.player,(Survival.motion s i).2.state) := by
    unfold Survival.tick
    simp only [beq_iff_eq,alive, ↓reduceIte]
    split <;> first | rfl | split <;> rfl
  have hb := congrArg Prod.fst same
  have hc := congrArg Prod.snd same
  change (Survival.tick s i).body = _ at hb
  change (Survival.tick s i).creatures = _ at hc
  rw [hc] at live
  simp only [Survival.body,hb,Option.getD_some]
  exact Creatures.encounter_separated _ _ _ _ _ _ _ _ _ live

theorem Survival.tick_hurt (s : Session) (i : Input)
    (damaged : (Survival.tick s i).health < s.health) : (Survival.tick s i).hurtTicks = 15 := by
  by_cases dead : s.health = 0
  · simp [Survival.tick, dead] at damaged
  let hp := s.health - (Survival.injury s (Survival.motion s i).1 (Survival.motion s i).2
                        (Survival.breathing s (Survival.motion s i).2.player)).damage
  have fields : ((Survival.tick s i).health, (Survival.tick s i).hurtTicks) =
      (hp, if hp < s.health then 15 else s.hurtTicks-1) := by
    unfold Survival.tick
    simp only [beq_iff_eq,dead, ↓reduceIte]
    split <;> first | rfl | split <;> rfl
  have health := congrArg Prod.fst fields
  have ticks := congrArg Prod.snd fields
  change (Survival.tick s i).health = hp at health
  change (Survival.tick s i).hurtTicks = _ at ticks
  rw [health] at damaged
  simpa only [damaged,ite_true] using ticks

end Voxel
