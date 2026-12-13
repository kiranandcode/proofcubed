import Voxel.Workbench
import Voxel.Daylight

namespace Voxel.Instruments

def compass := "overworld:compass"
def clock := "overworld:clock"

def heading (dx dz : Int) : String :=
  let north := decide (-dz*5 > dx.natAbs*2); let south := decide (dz*5 > dx.natAbs*2)
  let east := decide (dx*5 > dz.natAbs*2); let west := decide (-dx*5 > dz.natAbs*2)
  match north, south, east, west with
  | true, _, true, _ => "north-east" | true, _, _, true => "north-west"
  | _, true, true, _ => "south-east" | _, true, _, true => "south-west"
  | true, _, _, _ => "north" | _, true, _, _ => "south"
  | _, _, true, _ => "east" | _, _, _, true => "west" | _, _, _, _ => "here"

def compassReading (player spawn : Pos) : String :=
  let dx := spawn.x-player.x; let dz := spawn.z-player.z
  let distance := (dx*dx+dz*dz).toNat.sqrt
  if distance == 0 then "The needle spins. You are at spawn."
  else s!"The needle points {heading dx dz}, {distance} blocks to spawn."

def clockReading (worldTime : Nat) : String :=
  let t := Daylight.luantiTime worldTime

  if t < 4625 || t ≥ 19375 then "The dial shows the moon. It is night."
  else if t < 6125 then "The sun is rising on the dial."
  else if t < 17875 then "The dial shows the sun. It is day."
  else "The sun is setting on the dial."

def use (s : Session) : Option Session :=
  let held := (Workbench.hotbarStack s).name
  if s.health == 0 then none
  else if held == compass then some {s with message := compassReading s.player s.spawnPoint}
  else if held == clock then some {s with message := clockReading s.worldTime}
  else none

theorem use_only_messages {s next : Session} (h : use s = some next) : {next with message := s.message} = s := by
  unfold use at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

end Voxel.Instruments
