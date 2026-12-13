import Voxel.FirstPerson
import Voxel.Reachability

namespace Voxel

def yawDirection (yaw : Int) : Direction :=
  match ((yaw + 45) % 360) / 90 with
  | 0 => .south | 1 => .west | 2 => .north | _ => .east

def withinReach (player cell : Pos) : Bool :=
  let gap := fun (d : Int) => 2 * d.natAbs - 1
  let x := gap (cell.x - player.x)
  let y := gap (cell.y - (player.y + 1))
  let z := gap (cell.z - player.z)
  x*x + y*y + z*z ≤ 100

private def adjacent (a b : Pos) : Bool :=
  (a.x - b.x).natAbs + (a.y - b.y).natAbs + (a.z - b.z).natAbs == 1

private def safeInteract (s : Session) (a : Action) : Session :=
  let next := interact s a
  if canStand next.game.world s.player then next
  else { s with message := "Edit would remove your footing or block your headroom." }

private def editAt (s : Session) (p : Pos) (placing : Bool) : Session :=
  if withinReach s.player p then
    safeInteract s (if placing then Action.place p (materials[s.slot]?.getD .grass) else Action.mine p)
  else { s with message := "No block within reach." }

private def aimedEdit (s : Session) (yaw pitch : Int) (placing : Bool) : Session :=
  match crosshairHit s yaw pitch with
  | some (hit, air) =>
    if adjacent hit air && !(s.game.world.get hit).passable && (s.game.world.get air).passable then
      editAt s (if placing then air else hit) placing
    else {s with message := "No exposed block face."}
  | none => {s with message := "No block within reach."}

def jump (s : Session) (d : Direction) : Session :=
  let w := s.game.world
  let high : Pos := {s.player with y := s.player.y + 1}
  let above := fun (p : Pos) => {p with y := p.y + 1}
  let mid := d.advance high
  let dest := d.advance mid
  let clear := (w.get (above high)).passable && (w.get mid).passable && (w.get (above mid)).passable
  match if clear then landing w dest 3 else none with
  | some p => {s with player := p, facing := d, message := ""}
  | none => {s with facing := d, message := "Jump blocked or no safe landing."}

private theorem jump_wellFormed (s : Session) (h : s.WellFormed) (d : Direction) :
    (jump s d).WellFormed := by
  unfold jump
  dsimp only
  split
  · rename_i p landed
    refine ⟨h.addressed, ?_, h.slotValid, h.aimMin, h.aimMax⟩
    split at landed
    · exact landing_safe landed
    · cases landed
  · exact ⟨h.addressed, h.standing, h.slotValid, h.aimMin, h.aimMax⟩

private theorem jumping_world (s : Session) (d : Direction) : (jump s d).game.world = s.game.world := by
  unfold jump
  dsimp only
  split <;> rfl

private def playAction (s : Session) (op : String) (yaw pitch : Int) : Session :=
  let d := yawDirection yaw
  match op with
  | "forward" => walk s d
  | "back" => walk s d.right.right
  | "left" => walk s d.right.right.right
  | "right" => walk s d.right
  | "mine" => aimedEdit s yaw pitch false
  | "place" => aimedEdit s yaw pitch true
  | "craft" => command s "craft"
  | "pair" => command s "pair"
  | "1" => command s "1" | "2" => command s "2" | "3" => command s "3"
  | "4" => command s "4" | "5" => command s "5" | "6" => command s "6"
  | "jump" => jump s d
  | _ => s

def playCommand (s : Session) (op : String) (yaw pitch : Int) : Session :=
  let y := yaw % 360
  let p := max (-85) (min 85 pitch)
  { playAction s op y p with facing := yawDirection y, yaw := y, pitch := p }

private theorem safeInteract_wellFormed (s : Session) (h : s.WellFormed) (a : Action) :
    (safeInteract s a).WellFormed := by
  unfold safeInteract
  dsimp only
  split
  · rename_i standing
    exact ⟨wellAddressed_step h.addressed a, standing, h.slotValid, h.aimMin, h.aimMax⟩
  · exact ⟨h.addressed, h.standing, h.slotValid, h.aimMin, h.aimMax⟩

private theorem editAt_wellFormed (s : Session) (h : s.WellFormed) (p : Pos) (placing : Bool) :
    (editAt s p placing).WellFormed := by
  unfold editAt
  split
  · exact safeInteract_wellFormed s h _
  · exact ⟨h.addressed, h.standing, h.slotValid, h.aimMin, h.aimMax⟩

private theorem aimedEdit_wellFormed (s : Session) (h : s.WellFormed)
    (yaw pitch : Int) (placing : Bool) : (aimedEdit s yaw pitch placing).WellFormed := by
  unfold aimedEdit
  split
  · split
    · exact editAt_wellFormed s h _ _
    · exact ⟨h.addressed, h.standing, h.slotValid, h.aimMin, h.aimMax⟩
  · exact ⟨h.addressed, h.standing, h.slotValid, h.aimMin, h.aimMax⟩

theorem playCommand_wellFormed (s : Session) (h : s.WellFormed) (op : String) (yaw pitch : Int) :
    (playCommand s op yaw pitch).WellFormed := by
  have valid : (playAction s op (yaw % 360) (max (-85) (min 85 pitch))).WellFormed := by
    unfold playAction
    dsimp only
    split <;> first | exact walk_wellFormed s h _ | exact jump_wellFormed s h _ | exact aimedEdit_wellFormed s h _ _ _
                    | exact command_wellFormed s h _ | exact h
  exact ⟨valid.addressed, valid.standing, valid.slotValid, valid.aimMin, valid.aimMax⟩

private theorem editAt_frame (s : Session) (p q : Pos) (placing : Bool)
    (far : withinReach s.player q = false) : (editAt s p placing).game.world.get q = s.game.world.get q := by
  unfold editAt
  split
  · rename_i near
    have distinct : p ≠ q := by rintro rfl; simp_all
    have safe (a : Action) (hf : (step s.game a).world.get q = s.game.world.get q) :
        (safeInteract s a).game.world.get q = s.game.world.get q := by
      unfold safeInteract
      dsimp only
      split
      · exact hf
      · rfl
    apply safe
    cases placing with
    | false =>
      change (step s.game (.mine p)).world.get q = _
      simp only [step]
      split
      · exact World.get_set_of_ne _ _ _ _ distinct
      · rfl
    | true =>
      change (step s.game (.place p _)).world.get q = _
      simp only [step]
      split
      · exact World.get_set_of_ne _ _ _ _ distinct
      · rfl
  · rfl

private theorem aimedEdit_frame (s : Session) (yaw pitch : Int) (placing : Bool) (q : Pos)
    (far : withinReach s.player q = false) :
    (aimedEdit s yaw pitch placing).game.world.get q = s.game.world.get q := by
  unfold aimedEdit
  split
  · split
    · exact editAt_frame _ _ _ _ far
    · rfl
  · rfl

private theorem walking_world (s : Session) (d : Direction) : (walk s d).game.world = s.game.world := by
  unfold walk
  dsimp only [Id.run, pure]
  split <;> rfl

theorem playCommand_frame (s : Session) (op : String) (yaw pitch : Int) (q : Pos)
    (far : withinReach s.player q = false) : (playCommand s op yaw pitch).game.world.get q = s.game.world.get q := by
  change (playAction s op _ _).game.world.get q = _
  unfold playAction
  dsimp only
  split
  case h_7 =>
    simp only [command, interact, step]
    split <;> rfl
  case h_8 =>
    have craftW (g : Game) : (step g .craft).world = g.world := by
      simp only [step]; split <;> rfl
    simp only [command, craftPair, Rule.exec]
    split <;> simp [run, craftW]
  case h_5 => exact aimedEdit_frame _ _ _ _ _ far
  case h_6 => exact aimedEdit_frame _ _ _ _ _ far
  case h_15 => rw [jumping_world]
  case h_16 => rfl
  all_goals first | rw [walking_world] | skip
  all_goals
    simp +decide [command]
    split
    · split <;> rfl
    · rfl

theorem play_reachable_save_restore (inputs : List (String × Int × Int)) :
    let s := inputs.foldl (fun s (op, yaw, pitch) => playCommand s op yaw pitch) ({} : Session)
    ∃ loaded, s.save.restore = .ok loaded ∧ ∀ p, loaded.game.world.get p = s.game.world.get p := by
  apply Session.WellFormed.save_restore
  have preserved (s : Session) (h : s.WellFormed) :
      (inputs.foldl (fun s (op, yaw, pitch) => playCommand s op yaw pitch) s).WellFormed := by
    induction inputs generalizing s with
    | nil => exact h
    | cons a rest ih => exact ih _ (playCommand_wellFormed s h a.1 a.2.1 a.2.2)
  exact preserved _ initial_wellFormed

end Voxel
