import Voxel.SpawnerPlay
import Voxel.SpiderPlay
import Voxel.Fishing
import Voxel.Portals
import Voxel.TorchItems
import Voxel.CircuitItems
import Voxel.Boating
import Voxel.Railway
import Voxel.Saplings
import Voxel.Cows
import Voxel.Sheep
import Voxel.Lava
import Voxel.Falling

namespace Voxel.Simulation

private def wave (s : Session) : Flow.Batch :=
  let q := match s.waterQueue with
    | some q => q
    | none => Flow.seed s.game.world
  Flow.advance ⟨s.game.world,q.nextTick,0,[]⟩

def fluidClockEdge (physicsTime : Nat) : Bool := physicsTime%5 == 2 || physicsTime%5 == 4

theorem fluidClock_period (n : Nat) : fluidClockEdge (n+5) = fluidClockEdge n := by simp [fluidClockEdge]

theorem fluidClock_exact (n : Nat) : fluidClockEdge n = true ↔ n*2/5 < (n+1)*2/5 := by
  let q := n/5
  have cases : n = 5*q ∨ n = 5*q+1 ∨ n = 5*q+2 ∨ n = 5*q+3 ∨ n = 5*q+4 := by
    dsimp [q]
    omega
  rcases cases with h | h | h | h | h <;>
    rw [h] <;> simp [fluidClockEdge,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] <;> omega

private def waterWave (s : Session) : Session :=
  let next := wave s
  {s with game := {s.game with world := next.world}, lavaSchedule := s.wakeLava next.world next.writes, waterQueue := some next.queue,
            waterRevision := s.waterRevision+next.changes}

def waterTick (s : Session) : Session :=
  if s.health == 0 || !fluidClockEdge s.worldTime then s else
    waterWave s

def animals (old s : Session) : Session :=
  if s.health == 0 || Rails.carrying s.carts .pig then s else
    let result := Pigs.encounter s.game.world s.worldTime (Survival.body old) (Survival.body s) s.pigs (Cows.lightAt s)
    let pa := result.1
    if s.ridingCart.isSome || s.ridingBoat.isSome || s.creatures.mob.any (fun m => Contact.overlap pa m.body) then
      {s with pigs := result.2}
    else {s with pigs := result.2, body := some pa, player := if canStand s.game.world pa.cell then pa.cell else s.player}

theorem animals_safe (old s : Session) (h : s.WellFormed) : (animals old s).WellFormed := by
  unfold animals
  split
  · exact h
  · dsimp only
    split
    · exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩
    · refine ⟨h.addressed,?_,h.slotValid,h.aimMin,h.aimMax⟩
      split <;> first | assumption | exact h.standing

def tick (s : Session) (i : Physics.Input) : Session :=
  let wet := Boating.advance (Ground.farmTick (Ground.tick (waterTick s))) i
  let input := if s.ridingCart.isSome then {yaw := i.yaw} else i
  let next := SpiderPlay.tick <| Sheep.tick s <| Cows.tick s (animals s (Survival.tick wet input))
  Falling.tick <| Portals.tick <| SpawnerPlay.tick <| Fishing.tick <| Ranged.tick <| Lava.randomTick <| Lava.tick (Saplings.tick (Railway.step (CircuitItems.plates (TorchItems.sweep (CircuitItems.sweep (Crops.tick {next with furnaces := Furnaces.advance next.furnaces}))) (fluidClockEdge s.worldTime)) i (some s))) s.game.world.generator.isNether

private theorem waterWave_wellFormed (s : Session) (h : s.WellFormed) : (waterWave s).WellFormed := by
  unfold waterWave
  have same : CollisionView (wave s).world s.game.world := fun p => Flow.run_passable _ _ p
  refine ⟨Flow.run_closed World.WellAddressed (fun _ p b hw => hw.set p b) _ _ h.addressed,
            ?_,h.slotValid,h.aimMin,h.aimMax⟩
  exact (same.standing s.player).trans h.standing

theorem waterTick_wellFormed (s : Session) (h : s.WellFormed) : (waterTick s).WellFormed := by
  unfold waterTick
  split
  · exact h
  · exact waterWave_wellFormed _ h

private theorem stations_safe (s : Session) (h : s.WellFormed) :
    (Crops.tick {s with furnaces := Furnaces.advance s.furnaces}).WellFormed :=
  ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

theorem tick_wellFormed (s : Session) (i : Physics.Input) (h : s.WellFormed) :
    (tick s i).WellFormed := by
  unfold tick
  dsimp only
  apply Falling.tick_safe
  apply Portals.tick_safe
  apply SpawnerPlay.tick_safe
  apply Fishing.tick_safe
  apply Ranged.tick_safe
  apply Lava.randomTick_safe
  apply Lava.tick_safe
  apply Saplings.tick_safe
  apply Railway.step_safe
  apply CircuitItems.plates_safe
  apply TorchItems.sweep_safe
  apply CircuitItems.sweep_safe
  apply stations_safe
  let input := if s.ridingCart.isSome then {yaw := i.yaw} else i
  apply SpiderPlay.tick_safe
  apply Sheep.tick_safe
  apply Cows.tick_safe
  exact animals_safe s _ (Survival.tick_wellFormed _ input (Boating.advance_safe _ i (Ground.farmTick_safe _ (Ground.tick_safe _ (waterTick_wellFormed s h)))))

end Voxel.Simulation
