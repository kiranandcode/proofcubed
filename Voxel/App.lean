import Voxel.MinecraftCli
import Voxel.Launcher

namespace Voxel.App

private structure Options where
  worlds : System.FilePath
  save : Option System.FilePath
  assets : Option System.FilePath := none
  mods : System.FilePath
  frames : Option Nat := none
  smoke : Bool := false
  seed : Option Nat := none

private def parse (o : Options) : List String → Except String Options
  | [] => .ok o
  | "--save" :: p :: xs => parse {o with save := some p} xs
  | "--worlds" :: p :: xs => parse {o with worlds := p} xs
  | "--assets" :: p :: xs => parse {o with assets := some p} xs
  | "--mods" :: p :: xs => parse {o with mods := p} xs
  | "--seed" :: n :: xs => do
    let some seed := n.toInt? | throw "Expected an integer world seed"
    parse {o with seed := some seed.toInt64.toUInt64.toNat} xs
  | "--frames" :: n :: xs => do
    let some count := n.toNat? | throw "Expected a nonnegative frame count"
    parse {o with frames := some count} xs
  | "--smoke" :: xs => parse {o with frames := some 3, smoke := true} xs
  | x :: _ => .error s!"Unknown or incomplete option {x}"

private def creatureDirectory (choice : Option System.FilePath) : IO System.FilePath := do
  if let some root := choice then return root / "creatures"
  let bin ← IO.appDir
  for root in [bin / "assets", bin / "../Resources/assets", bin / "../share/proofcubed/assets",
               bin / "../../../assets", (← IO.currentDir) / "assets"] do
    let dir := root / "creatures"
    if ← dir.isDir then return dir
  throw (IO.userError "Creature assets are missing. Pass --assets PATH to the ProofCubed assets directory.")

private def creatureSkin (dir : System.FilePath) (name : String) : IO ByteArray := do
  let path := dir / (name ++ ".rgba")
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == 64*32*4 do
    throw (IO.userError s!"Expected a 64 by 32 RGBA texture at {path}")
  return bytes

def main (args : List String) : IO UInt32 := do
  if let "--import-minecraft" :: rest := args then return ← MinecraftCli.run rest
  if args == ["--help"] then
    IO.println "proofcubed [--worlds DIR] [--save PATH] [--seed N] [--assets DIR] [--mods DIR] [--frames COUNT] [--smoke]"
    IO.println ("proofcubed " ++ MinecraftCli.usage)
    return 0
  let home := System.FilePath.mk ((← IO.getEnv "HOME").getD ".")
  let data := home / ".local/share/proofcubed"
  let defaults : Options := {worlds := data, save := none, mods := data / "mods"}
  let opts ← IO.ofExcept (parse defaults args)
  let dir ← creatureDirectory opts.assets
  let graphics ← Native.openGame (← creatureSkin dir "player") (← creatureSkin dir "pig")
    (← creatureSkin dir "cow") (← creatureSkin dir "spider") (← creatureSkin dir "sheep") (← creatureSkin dir "fleece")
  try
    let mods ← loadMods opts.mods
    if opts.smoke then
      discard <| Native.run {} graphics mods none opts.frames
    else if let some path := opts.save.orElse (fun _ => opts.frames.map fun _ => opts.worlds / "world.json") then
      discard <| withWorldLock path do Native.run (← loadSession path opts.seed) graphics mods (some path) opts.frames
    else Native.Launcher.run opts.worlds graphics mods opts.seed
  finally Native.closeGPU
  return 0

end Voxel.App
