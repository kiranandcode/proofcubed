import Voxel.Reachability

namespace Voxel

def CollisionView (a b : World) : Prop := ∀ p, (a.get p).passable = (b.get p).passable

theorem CollisionView.standing {a b : World} (h : CollisionView a b) (p : Pos) :
    canStand a p = canStand b p := by
  unfold CollisionView at h
  simp only [canStand,h]

theorem CollisionView.body {a b : World} (h : CollisionView a b) (v : Physics.Body)
    (shape : ∀ p, ¬(a.get p).passable = true →
      ((a.get p == .soulSand), (a.get p).isSnow) = ((b.get p == .soulSand), (b.get p).isSnow)) :
    Physics.canOccupy a v = Physics.canOccupy b v := by
  apply Bool.eq_iff_iff.mpr
  unfold CollisionView at h
  have same (p : Pos) : Physics.clearAt (a.get p) v.y p.y = Physics.clearAt (b.get p) v.y p.y := by
    by_cases pass : (a.get p).passable = true
    · simp [Physics.clearAt, pass, ← h p]
    · obtain ⟨sand,snow⟩ := Prod.mk.inj (shape p pass)
      simp only [Physics.clearAt,h,sand,snow]
  simp only [Physics.canOccupy_iff,same]

theorem CollisionView.write (w : World) (p : Pos) (b : Block)
    (legal : b.passable = (w.get p).passable) : CollisionView (w.set p b) w := by
  intro q
  by_cases eq : p = q
  · subst q; simpa only [World.get_set] using legal
  · rw [World.get_set_of_ne _ _ _ _ eq]

theorem CollisionView.write_body (w : World) (p : Pos) (b : Block)
    (legal : b.passable = (w.get p).passable) (shape : ¬ b.passable = true → ((b == .soulSand), b.isSnow) = ((w.get p == .soulSand), (w.get p).isSnow))
    (v : Physics.Body) : Physics.canOccupy (w.set p b) v = Physics.canOccupy w v := by
  apply (CollisionView.write w p b legal).body v
  intro q
  by_cases eq : p = q
  · subst q; simpa only [World.get_set] using shape
  · rw [World.get_set_of_ne _ _ _ _ eq]; intro; rfl

end Voxel
