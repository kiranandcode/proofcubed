import Voxel.Workbench
import Voxel.Specialize
import Voxel.Effects
import Lean.Data.Json.Parser

namespace Voxel
open Lean

deriving instance ToJson, FromJson for Action
deriving instance ToJson, FromJson for Rule

structure GameMod where
  id : String
  title : String
  rule : Rule
  deriving ToJson, FromJson

def bundledMod : GameMod := ⟨"batch-craft", "Batch craft", craftPair⟩

def loadMods (dir : System.FilePath) : IO (Array GameMod) := do
  let mut mods := #[bundledMod]
  if !(← dir.isDir) then return mods
  let files := (← dir.readDir).map (·.path)
  for path in files.qsort (fun a b => a.toString < b.toString) do
    if path.extension != some "json" then continue
    let read : Except String GameMod := (Json.parse (← IO.FS.readFile path.toString)) >>= fromJson?
    let mod ← IO.ofExcept (read.mapError fun msg => s!"{path}: {msg}")
    if mod.id.isEmpty || mod.title.isEmpty || mods.any (fun old => old.id == mod.id) then
      throw (IO.userError s!"{path}: empty title or duplicate/empty mod id {mod.id}")
    mods := mods.push mod
  return mods

def GameMod.optimized (mod : GameMod) (s : Game) : Rule :=
  mod.rule.specialize .wood (Bounds.exact s.inventory.wood)

theorem GameMod.optimized_correct (mod : GameMod) (s : Game) :
    (mod.optimized s).exec s = mod.rule.exec s := by
  apply Rule.exec_specialize
  exact ⟨Nat.le_refl _, Nat.le_refl _⟩

def Session.permitsRule (s : Session) (w : World) : Bool :=
  canStand w s.player && Physics.canOccupy w (s.body.getD (Physics.spawn s.player)) && s.health > 0

def commitStock (before after : Session) : Session :=
  match Workbench.projectCounts before after with
  | none => {before with message := "Inventory is full."}
  | some crafting => {after with crafting}

def GameMod.candidate (mod : GameMod) (s : Session) (g : Game) : Session :=
  let range := mod.rule.infer .wood (Bounds.exact s.game.inventory.wood)
  {s.ruleCandidate mod.rule g with message := s!"{mod.title} | wood {range.lo}..{range.hi}"}

def GameMod.apply (mod : GameMod) (s : Session) : Session :=
  let g := (mod.optimized s.game).exec s.game
  if s.permitsRule g.world then commitStock s (mod.candidate s g)
  else {s with message := s!"{mod.title} cannot run here."}

end Voxel
