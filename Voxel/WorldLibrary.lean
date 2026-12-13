import Voxel.Storage

namespace Voxel.WorldLibrary
open System

def validName (name : String) : Bool :=
  !name.isEmpty && name.length ≤ 32 && name == name.trimAscii.toString &&
    name.toList.all (fun c => c.isAlphanum || c == ' ' || c == '-' || c == '_')

structure Entry where
  name : String
  modified : IO.FS.SystemTime
  deriving Inhabited

def Entry.age (entry : Entry) (now : Int) : String := Id.run do
  let seconds := (now-entry.modified.sec).toNat
  if seconds < 60 then return "Saved just now"
  let (n,unit) := if seconds < 3600 then (seconds/60,"minute")
    else if seconds < 86400 then (seconds/3600,"hour") else (seconds/86400,"day")
  return s!"Saved {n} {unit}{if n == 1 then "" else "s"} ago"

def list (root : FilePath) : IO (Array Entry) := do
  if !(← root.pathExists) then return #[]
  let mut entries := #[]
  for entry in ← root.readDir do
    if entry.path.extension != some "json" then continue
    let some name := entry.path.fileStem | continue
    if name.startsWith "." || name.contains ".pre-" then continue
    let .ok info ← entry.path.metadata.toBaseIO | continue
    if info.type == .file then entries := entries.push {name, modified := info.modified}
  return entries.qsort fun a b => a.modified > b.modified ||
    (a.modified == b.modified && a.name < b.name)

def create (root : FilePath) (name : String) (seed : Option Nat := none) : IO FilePath := do
  unless validName name do throw (IO.userError "Use 1-32 letters, numbers, spaces, dashes or underscores.")
  let path := root / (name ++ ".json")
  withWorldLock path do
    if ← path.pathExists then throw (IO.userError "A world with that name already exists.")
    persistSession (← loadSession path seed) path
  return path

end Voxel.WorldLibrary
