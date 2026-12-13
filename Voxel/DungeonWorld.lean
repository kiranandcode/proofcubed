import Voxel.Session

namespace Voxel.DungeonWorld

def nearPlayer (s : Session) : Session := Id.run do
  let .overworld seed := s.game.world.generator | return s
  let some visited := s.dungeonChunks | return s
  let cx := s.player.x / 16
  let cz := s.player.z / 16
  let some next := visited.reserve? (cx, cz) | return s
  let state := {s with dungeonChunks := some next}
  let value := (hash (seed, cx, cz)).toNat
  if value % 9 != 0 then return state
  let centre : Pos := ⟨16*cx+8, -18+((value/9)%6 : Nat), 16*cz+8⟩
  let mut world := s.game.world
  for i in [:9] do for j in [:7] do for k in [:5] do
    let p := Pos.mk (centre.x+i-4) (centre.y+k-1) (centre.z+j-3)
    let old := s.game.world.get p
    if (s.game.world.chunks[p.chunk]?).any (·.contains p.offset) || old.isLiquid ||
        (p.x == s.player.x && p.z == s.player.z && (p.y-s.player.y).natAbs < 3) then return state
    let wall := i == 0 || j == 0 || i == 8 || j == 6
    let door := j == 3 && k > 0 && k < 4
    let block := if k == 0 || k == 4 || (wall && !door) then Block.cobble else .air
    world := world.set p block
  world := world.set centre .spiderSpawner
  return {state with
    game := {s.game with world}
    groundRevision := s.groundRevision+1
    cages := s.cages.push (DungeonActors.cage centre world.generator)}

end Voxel.DungeonWorld
