import Voxel.Session

namespace Voxel

def lastEdit (edits : List (Pos × Block)) (p : Pos) : Option Block :=
  edits.findSomeRev? fun (q, b) => if q = p then some b else none

private theorem replay_get (w : World) (edits : List (Pos × Block)) (p : Pos) :
    (edits.foldl (fun w (q, b) => w.set q b) w).get p =
      (lastEdit edits p).getD (w.get p) := by
  induction edits generalizing w with
  | nil => rfl
  | cons edit edits ih =>
    rcases edit with ⟨q, b⟩
    rw [List.foldl_cons, ih]
    cases h : lastEdit edits p <;> by_cases he : q = p <;>
      simp_all [lastEdit, List.findSomeRev?, World.get_set_of_ne, -List.findSomeRev?_eq_findSome?_reverse]

theorem Save.restore_get (v : Save) (s : Session) (hr : v.restore = .ok s) (p : Pos) :
    s.game.world.get p = (lastEdit v.edits.toList p).getD ((World.generated v.generator).baseTerrain p) := by
  unfold Save.restore at hr
  split at hr
  · cases hr
  · dsimp only at hr
    split at hr
    · cases hr
    · cases hr
      change (v.edits.foldl (fun w (q,b) => w.set q b) (World.generated v.generator)).get p = _
      rw [← Array.foldl_toList, replay_get, World.get_generated]

private def entries (w : World) : List (Pos × Block) :=
  w.chunks.toList.flatMap fun (k, c) => c.toList.map fun (i,b) => (unpack k i, b)

private theorem encoded_entries (s : Session) : s.save.edits.toList = entries s.game.world := by
  simp [Session.save, entries, Std.HashMap.forIn_eq_forIn_toList]
  rw [Array.foldl_toList_eq_flatMap (G := fun (a : ChunkKey × Chunk) =>
    a.2.toList.map fun (i,b) => (unpack a.1 i,b)) (by intro acc a; simp)]
  simp

def World.WellAddressed (w : World) : Prop :=
  ∀ (k : ChunkKey) (c : Chunk), w.chunks[k]? = some c → ∀ (i : Int) (b : Block), c[i]? = some b → 0 ≤ i ∧ i < 4096

@[simp] theorem World.wellAddressed_empty : World.empty.WellAddressed := by
  intro k c hc
  simp [World.empty, World.generated] at hc

theorem World.WellAddressed.set {w : World} (hw : w.WellAddressed) (p : Pos) (b : Block) :
    (w.set p b).WellAddressed := by
  let old := w.chunks[p.chunk]?.getD ∅
  let updated := if b = w.baseTerrain p then old.erase p.offset else old.insert p.offset b
  have hu (i : Int) (d : Block) (hi : updated[i]? = some d) : 0 ≤ i ∧ i < 4096 := by
    by_cases same : p.offset = i
    · exact same ▸ p.offset_bounds
    · have hold : old[i]? = some d := by
        by_cases generated : b = w.baseTerrain p <;> simpa [updated, generated, same,
          Std.HashMap.getElem?_erase, Std.HashMap.getElem?_insert] using hi
      cases hc : w.chunks[p.chunk]? with
      | none => simp [old, hc] at hold
      | some c => exact hw _ c hc i d (by simpa [old,hc] using hold)
  intro k c hc i d hi
  let cleared := {w with leafDecay := w.leafDecay.erase (p.x,p.y,p.z)}
  change ((if updated.isEmpty then {cleared with chunks := w.chunks.erase p.chunk} else
    {cleared with chunks := w.chunks.insert p.chunk updated}) : World).chunks[k]? = some c at hc
  by_cases same : p.chunk = k
  · by_cases clear : updated.isEmpty
    · simp [clear,same] at hc
    · have heq : updated = c := by simpa [clear,same] using hc
      exact hu i d (heq ▸ hi)
  · have hk : w.chunks[k]? = some c := by
      by_cases clear : updated.isEmpty <;> simpa [clear,same,Std.HashMap.getElem?_erase,
        Std.HashMap.getElem?_insert] using hc
    exact hw k c hk i d hi

theorem World.WellAddressed.withOreVeins (w : World) (h : w.WellAddressed) (home : Pos) :
    (w.withOreVeins home).WellAddressed := by
  have go (xs : List (Pos × World.OreKind)) (base : World) (valid : base.WellAddressed) :
      (xs.foldl (fun world (q,k) => world.exposeOre q k) base).WellAddressed := by
    induction xs generalizing base with
    | nil => exact valid
    | cons q qs ih =>
      obtain ⟨q,k⟩ := q
      apply ih
      change (base.exposeOre q k).WellAddressed
      unfold World.exposeOre
      split <;> first | apply valid.set | exact valid
  simpa [World.withOreVeins,Array.foldl_toList] using go (World.oreDeposits home).toList w h

theorem wellAddressed_step {s : Game} (hw : s.world.WellAddressed) (a : Action) :
    (step s a).world.WellAddressed := by
  cases a <;> simp only [step] <;> split <;> first | exact hw | exact hw.set _ _

theorem wellAddressed_run {s : Game} (hw : s.world.WellAddressed) (as : List Action) :
    (run s as).world.WellAddressed := by
  induction as generalizing s with
  | nil => exact hw
  | cons a rest ih => exact ih (wellAddressed_step hw a)

private theorem address_unpack (k : ChunkKey) (i : Int) (h : 0 ≤ i ∧ i < 4096) :
    (unpack k i).chunk = k ∧ (unpack k i).offset = i := by
  rcases k with ⟨x,y,z⟩
  simp [unpack, Pos.chunk, Pos.offset, Prod.mk.injEq] <;> omega

private def stored (w : World) (p : Pos) : Option Block :=
  w.chunks[p.chunk]?.bind fun c => c[p.offset]?

private theorem mem_entries (w : World) (h : w.WellAddressed) (p : Pos) (b : Block) :
    (p,b) ∈ entries w ↔ stored w p = some b := by
  simp only [entries, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq,
    Std.HashMap.mem_toList_iff_getElem?_eq_some, stored, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x,y,z, c, hk, i, b', hi, rfl, rfl⟩
    let k : ChunkKey := (x,y,z)
    obtain ⟨hc, ho⟩ := address_unpack k i (h k c hk i b' hi)
    change ∃ c, w.chunks[(unpack k i).chunk]? = some c ∧ c[(unpack k i).offset]? = some b'
    rw [hc, ho]
    exact ⟨c, hk, hi⟩
  · rintro ⟨c,hc,hi⟩
    exact ⟨p.chunk.1, p.chunk.2.1, p.chunk.2.2, c, hc, p.offset, b, hi, unpack_address p, rfl⟩

private theorem encoded_lastEdit (s : Session) (hw : s.game.world.WellAddressed) (p : Pos) :
    (lastEdit s.save.edits.toList p).getD ((World.generated s.save.generator).baseTerrain p) = s.game.world.get p := by
  rw [encoded_entries]
  have read_eq (w : World) : w.get p = (stored w p).getD (w.baseTerrain p) := by
    change (match stored w p with | some b => b | none => w.baseTerrain p) = _
    cases stored w p <;> rfl
  rw [read_eq]
  congr 1
  cases h : lastEdit (entries s.game.world) p with
  | some b =>
    simp only [lastEdit, List.findSomeRev?_eq_findSome?_reverse] at h
    obtain ⟨⟨q,d⟩, hm, he⟩ := List.exists_of_findSome?_eq_some h
    simp only [List.mem_reverse] at hm
    split at he <;> simp_all [mem_entries _ hw]
  | none =>
    cases hs : stored s.game.world p with
    | none => rfl
    | some b =>
      have hm := (mem_entries _ hw _ _).mpr hs
      simp only [lastEdit, List.findSomeRev?_eq_findSome?_reverse, List.findSome?_eq_none_iff,
        List.mem_reverse] at h
      simpa using h (p,b) hm

theorem Session.replay_save_get (s : Session) (hw : s.game.world.WellAddressed) (p : Pos) :
    (s.save.edits.foldl (fun w (q,b) => w.set q b) (World.generated s.save.generator)).get p = s.game.world.get p := by
  rw [← Array.foldl_toList, replay_get, World.get_generated, encoded_lastEdit s hw p]

theorem Session.save_restore_get (s loaded : Session) (hw : s.game.world.WellAddressed)
    (hr : s.save.restore = .ok loaded) (p : Pos) :
    loaded.game.world.get p = s.game.world.get p := by
  rw [Save.restore_get _ _ hr, encoded_lastEdit s hw p]

end Voxel
