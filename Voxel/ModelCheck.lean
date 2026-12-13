import Voxel.Analysis

namespace Voxel.ModelCheck

abbrev Choice := String × Rule

def replay (s : Game) (trace : List Choice) : Game :=
  trace.foldl (fun g choice => choice.2.exec g) s

section Search
variable {σ α : Type} (step : σ → α → σ)

def search (choices : List α) (goal : σ → Bool) : Nat → σ → Option (List α)
  | 0, s => if goal s then some [] else none
  | n + 1, s =>
    if goal s then some [] else
      choices.findSome? fun choice =>
        (search choices goal n (step s choice)).map (choice :: ·)

theorem search_sound {choices : List α} {goal : σ → Bool} {depth : Nat}
    {s : σ} {trace : List α} (h : search step choices goal depth s = some trace) :
    trace.length ≤ depth ∧ (∀ c ∈ trace, c ∈ choices) ∧ goal (trace.foldl step s) = true := by
  induction depth generalizing s trace with
  | zero =>
    simp only [search] at h
    split at h
    · cases h
      simp_all
    · cases h
  | succ n ih =>
    simp only [search] at h
    split at h
    · cases h
      simp_all
    · obtain ⟨choice, hc, hm⟩ := List.exists_of_findSome?_eq_some h
      cases ht : search step choices goal n (step s choice) with
      | none => simp [ht] at hm
      | some tail =>
        simp only [ht, Option.map_some, Option.some.injEq] at hm
        subst trace
        obtain ⟨length, legal, reaches⟩ := ih ht
        exact ⟨Nat.succ_le_succ length, by simpa [hc] using legal, reaches⟩

theorem search_complete {choices : List α} {goal : σ → Bool} {depth : Nat}
    {s : σ} {trace : List α} (length : trace.length ≤ depth)
    (legal : ∀ c ∈ trace, c ∈ choices) (reaches : goal (trace.foldl step s) = true) :
    (search step choices goal depth s).isSome = true := by
  induction depth generalizing s trace with
  | zero =>
    have : trace = [] := List.length_eq_zero_iff.mp (by omega)
    subst trace
    simpa [search] using reaches
  | succ n ih =>
    by_cases reached : goal s
    · simp [search, reached]
    · cases trace with
      | nil => exact False.elim (reached reaches)
      | cons c rest =>
        have sub : (search step choices goal n (step s c)).isSome = true :=
          ih (by simpa using length) (fun a ha => legal a (.tail _ ha)) reaches
        have hc := legal c (.head _)
        simp only [search, ite_eq_right reached]
        cases hs : choices.findSome? (fun choice =>
            (search step choices goal n (step s choice)).map (choice :: ·)) with
        | some path => rfl
        | none =>
          have miss := List.findSome?_eq_none_iff.mp hs c hc
          cases hz : search step choices goal n (step s c) <;> simp_all

end Search

def findTrace (choices : List Choice) (goal : Game → Bool) (depth : Nat) (s : Game) : Option (List Choice) :=
  search (fun g c => c.2.exec g) choices goal depth s

theorem findTrace_sound {choices : List Choice} {goal : Game → Bool} {depth : Nat}
    {s : Game} {trace : List Choice} (h : findTrace choices goal depth s = some trace) :
    trace.length ≤ depth ∧ (∀ c ∈ trace, c ∈ choices) ∧ goal (replay s trace) = true :=
  search_sound _ h

theorem findTrace_complete {choices : List Choice} {goal : Game → Bool} {depth : Nat}
    {s : Game} {trace : List Choice} (length : trace.length ≤ depth)
    (legal : ∀ c ∈ trace, c ∈ choices) (reaches : goal (replay s trace) = true) :
    (findTrace choices goal depth s).isSome = true :=
  search_complete _ length legal reaches

def spawnRules : List Choice :=
  let trunk : Pos := ⟨4, surface 4 4 + 1, 4⟩
  [("mine", .actions [.mine trunk]), ("craft", .actions [.craft]),
   ("place", .actions [.place trunk .planks]), ("pair", craftPair)]

def achievementTrace (a : Achievement) (depth : Nat) : Option (List String) :=
  (findTrace spawnRules (fun g => unlocked g a) depth Game.initial).map (List.map Prod.fst)

end Voxel.ModelCheck
