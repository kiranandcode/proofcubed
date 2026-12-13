import Voxel.World
import Voxel.FishItems

namespace Voxel.Milestones

structure Badge where
  id : String
  title : String
  icon : String
  parent : Option String
  deriving Repr, Inhabited, BEq

def all : List Badge := [
  ⟨"inventory","Pack Check","badge:book",none⟩,
  ⟨"wood","Timber","default:tree",some "inventory"⟩,
  ⟨"table","Workshop","overworld:workbench",some "wood"⟩,
  ⟨"pick","First Pick","default:pick_wood",some "table"⟩,
  ⟨"furnace","Kiln Builder","default:furnace",some "pick"⟩,
  ⟨"iron","Ironwork","default:steel_ingot",some "furnace"⟩,
  ⟨"hoe","Till the Soil","farming:hoe_wood",some "table"⟩,
  ⟨"bread","First Loaf","farming:bread",some "hoe"⟩,
  ⟨"stonePick","Stone Tools","default:pick_stone",some "pick"⟩,
  ⟨"rail","Long Haul","carts:rail",some "iron"⟩,
  ⟨"sword","Armed","default:sword_wood",some "table"⟩,
  ⟨"hunter","Night Watch","badge:bone",some "sword"⟩,
  ⟨"cow","Hideworker","mobs:leather",some "sword"⟩,
  ⟨"fish","River Supper",Fishing.cooked,some "furnace"⟩]

inductive Event where
  | openInventory | pickup (item : String) | craft (item : String) | smelt (item : String)
  | killMonster | rideKilometer
  deriving Repr, BEq

def Event.key : Event → Option String
  | .openInventory => some "inventory"
  | .pickup "default:tree" => some "wood"
  | .pickup "mobs:leather" => some "cow"
  | .craft "overworld:workbench" => some "table"
  | .craft "default:pick_wood" => some "pick"
  | .craft "default:furnace" => some "furnace"
  | .craft "farming:hoe_wood" => some "hoe"
  | .craft "farming:bread" => some "bread"
  | .craft "default:pick_stone" => some "stonePick"
  | .craft "default:sword_wood" => some "sword"
  | .smelt "overworld:fish_cooked" => some "fish"
  | .smelt "default:steel_ingot" => some "iron"
  | .killMonster => some "hunter"
  | .rideKilometer => some "rail"
  | _ => none

def lookup (id : String) := all.find? (fun badge => badge.id == id)

def grant (earned : List String) (badge : Badge) : List String :=
  if !earned.contains badge.id && badge.parent.all earned.contains then earned ++ [badge.id] else earned

def record (earned : List String) (event : Event) : List String :=
  match event.key.bind lookup with | some badge => grant earned badge | none => earned

theorem grant_requires (earned : List String) (badge : Badge) (h : grant earned badge ≠ earned) :
    badge.id ∉ earned ∧ ∀ p ∈ badge.parent, p ∈ earned := by
  unfold grant at h
  split at h
  · rename_i ok
    cases hp : badge.parent <;> simp_all [Option.all]
  · contradiction

theorem earned_persists (earned : List String) (event : Event) (id : String) (h : id ∈ earned) :
    id ∈ record earned event := by
  unfold record
  split
  · unfold grant; split <;> simp_all
  · exact h

theorem once (earned : List String) (badge : Badge) (h : badge.id ∈ earned) :
    grant earned badge = earned := by simp [grant,h]

def kilometer (start finish : Pos) : Bool :=
  let x := finish.x-start.x
  let y := finish.y-start.y
  let z := finish.z-start.z
  x*x+y*y+z*z ≥ 1000000

def popupY (elapsed : Nat) : Int :=
  let phase := min elapsed (3000-min elapsed 3000)
  let n := 3000-min 3000 (8*phase)
  0 - (Int.ofNat (36*n^4/3000^4))

end Voxel.Milestones
