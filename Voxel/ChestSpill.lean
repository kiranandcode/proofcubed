import Voxel.Chests
import Voxel.Furnaces
import Voxel.Drops
import Voxel.Analysis

namespace Voxel.ChestSpill
open Crafting

structure State where
  chests : Chests.Table
  opened : Option Pos
  drops : Array Drops.Item
  furnaces : Furnaces.Table := #[]
  furnace : Option Pos := none
  owners : Option Chests.View := none

private def emit (p : Pos) (s : Stack) (drops : Array Drops.Item) : Array Drops.Item :=
  if s.count == 0 then drops else
    drops.push {name := s.name, count := s.count, wear := s.wear,
                x := 1000*p.x+500, y := 1000*p.y+400, z := 1000*p.z+500}

def spill (p : Pos) (cells : Array Stack) (drops : Array Drops.Item) : Array Drops.Item :=
  cells.foldl (fun acc s => emit p s acc) drops

def observe (s : State) (g : Game) : Action → State
  | .mine p =>
    if g.world.get p == .chest || g.world.get p == .dispenser then
      {s with
        chests := Chests.erase s.chests p
        opened := s.opened.filter (fun q => !(s.owners.getD (Chests.view g.world q)).contains p)
        drops := spill p (Chests.get s.chests p) s.drops}
    else if g.world.get p == .furnace then
      {s with
        furnaces := Furnaces.erase s.furnaces p
        furnace := if s.furnace == some p then none else s.furnace
        drops := spill p (Furnaces.get s.furnaces p).cells s.drops}
    else s
  | _ => s

theorem mining_owner_invalidates (s : State) (g : Game) (p selected : Pos)
    (block : g.world.get p = .chest) (opened : s.opened = some selected)
    (owner : (s.owners.getD (Chests.view g.world selected)).contains p = true) :
    (observe s g (.mine p)).opened = none := by
  simp [observe,block,opened,owner]

private def actions : List Action → Game → State → Game × State
  | [], g, s => (g,s)
  | a::rest, g, s => actions rest (step g a) (observe s g a)

def execute : Rule → Game → State → Game × State
  | .actions steps,g,s => actions steps g s
  | .seq first next,g,s =>
    let r := execute first g s
    execute next r.1 r.2
  | .ifStock b n yes no,g,s => if n ≤ g.inventory b then execute yes g s else execute no g s

private theorem actions_game (steps : List Action) (g : Game) (s : State) : (actions steps g s).1 = run g steps := by
  induction steps generalizing g s with
  | nil => rfl
  | cons a rest ih => exact ih _ _

theorem execute_game (r : Rule) (g : Game) (s : State) : (execute r g s).1 = r.exec g := by
  induction r generalizing g s with
  | actions steps => exact actions_game ..
  | seq first next ih jh => simp only [execute, Rule.exec, jh, ih]
  | ifStock b n yes no ih jh => simp only [execute,Rule.exec]; split <;> simp [ih,jh]

def count (cells : Array Stack) := (cells.toList.map Stack.count).sum

theorem spill_count (p : Pos) (cells : Array Stack) (drops : Array Drops.Item) :
    Drops.quantity (spill p cells drops) = Drops.quantity drops + count cells := by
  have fold (xs : List Stack) (ds : Array Drops.Item) :
      Drops.quantity (xs.foldl (fun acc s => emit p s acc) ds) = Drops.quantity ds + (xs.map Stack.count).sum := by
    induction xs generalizing ds with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons]
      rw [ih]
      unfold emit
      split <;> simp_all [Drops.quantity] <;> omega
  simpa [spill,count,Array.foldl_toList] using fold cells.toList drops

theorem spill_quantityOf (p : Pos) (cells : Array Stack) (drops : Array Drops.Item) (name : String) (wear : Nat) :
    Drops.quantityOf (spill p cells drops) name wear =
      Drops.quantityOf drops name wear + Drops.collectedOf cells.toList name wear := by
  have one (s : Stack) (ds : Array Drops.Item) : Drops.quantityOf (emit p s ds) name wear =
      Drops.quantityOf ds name wear + Drops.collectedOf [s] name wear := by
    unfold emit
    split
    · rename_i empty
      have zero : Drops.collectedOf [s] name wear = 0 := by
        change (if s.name == name && s.wear == wear then s.count else 0) + 0 = 0
        simp [beq_iff_eq.mp empty]
      simp [zero]
    · simp [Drops.quantityOf,Drops.collectedOf]
  have fold (xs : List Stack) (ds : Array Drops.Item) :
      Drops.quantityOf (xs.foldl (fun acc s => emit p s acc) ds) name wear =
        Drops.quantityOf ds name wear + Drops.collectedOf xs name wear := by
    induction xs generalizing ds with
    | nil => simp [Drops.collectedOf]
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih,one]
      simp [Drops.collectedOf,Nat.add_assoc]
  simpa [spill,Array.foldl_toList] using fold cells.toList drops

end Voxel.ChestSpill
