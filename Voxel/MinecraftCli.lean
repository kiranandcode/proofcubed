import Voxel.Minecraft
import Voxel.Storage

namespace Voxel.MinecraftCli

def usage := "--import-minecraft SOURCE NEW_SAVE [X Z [CHUNK_RADIUS]]"

private def expect (opt : Option α) (message : String) : IO α :=
  match opt with
  | some v => pure v
  | none => throw (IO.userError message)

def run (args : List String) : IO UInt32 := do
  let src :: dest :: coords := args | throw (IO.userError usage)
  let source := System.FilePath.mk src
  let path := System.FilePath.mk dest
  let coord := fun (s : String) => expect s.toInt? "Expected integer block coordinate"
  let (x,z,radius) ← match coords with
    | [] => do
      let (x,z) ← Minecraft.spawnXZ source
      pure (x,z,0)
    | [x,z] => do pure (← coord x, ← coord z, 0)
    | [x,z,r] => do pure (← coord x, ← coord z, ← expect r.toNat? "Expected chunk radius 0–2")
    | _ => throw (IO.userError usage)
  if radius > 2 then throw (IO.userError "Chunk radius must be 0–2")
  withWorldLock path do
    if ← path.pathExists then throw (IO.userError "Choose a new destination save")
    let imported ← Minecraft.importArea source x z radius
    let session : Session := {oreVeinsReady := true, armour := imported.armour, game := {Game.initial with world := imported.world.withFrontierDiamonds imported.spawn},
                              chests := imported.chests, furnaces := imported.furnaces, player := imported.spawn, spawnPoint := imported.spawn}
    let session := {session with rails := imported.rails, carts := imported.carts, circuit := DetectorRail.syncPower imported.rails (Redstone.compile imported.circuitParts)}
    if !canStand imported.world imported.spawn then throw (IO.userError "Imported spawn has no safe footing")
    persistSession session path
    IO.println s!"Imported {imported.chunks} chunks to {path} ({imported.missing} missing). Spawn {repr imported.spawn}."
    for (name,count) in imported.substitutions do IO.println s!"  {name}: {count} substitutions"
  return 0

end Voxel.MinecraftCli
