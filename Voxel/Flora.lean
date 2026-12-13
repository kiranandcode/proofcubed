import Std

namespace Voxel

inductive Flora where
  | tallGrass | fern | dryBush | dandelion | rose | brownMushroom | redMushroom | reeds | cactus | pumpkinSouth | pumpkinWest | pumpkinNorth | pumpkinEast
  deriving Inhabited, BEq, ReflBEq, LawfulBEq, DecidableEq, Hashable, Repr

namespace Flora

def all : List Flora := [.tallGrass, .fern, .dryBush, .dandelion, .rose, .brownMushroom, .redMushroom, .reeds, .cactus, .pumpkinSouth, .pumpkinWest, .pumpkinNorth, .pumpkinEast]

def id : Flora → Nat
  | .tallGrass => 31
  | .fern => 31
  | .dryBush => 32
  | .dandelion => 37
  | .rose => 38
  | .brownMushroom => 39
  | .redMushroom => 40
  | .reeds => 83
  | .cactus => 81
  | .pumpkinSouth => 86
  | .pumpkinWest => 86
  | .pumpkinNorth => 86
  | .pumpkinEast => 86

def dataVal : Flora → Nat
  | .tallGrass => 1
  | .fern => 2
  | .dryBush => 0
  | .dandelion => 0
  | .rose => 0
  | .brownMushroom => 0
  | .redMushroom => 0
  | .reeds => 0
  | .cactus => 0
  | .pumpkinSouth => 0
  | .pumpkinWest => 1
  | .pumpkinNorth => 2
  | .pumpkinEast => 3

def title : Flora → String
  | .tallGrass => "Tall grass"
  | .fern => "Fern"
  | .dryBush => "Dead bush"
  | .dandelion => "Dandelion"
  | .rose => "Rose"
  | .brownMushroom => "Brown mushroom"
  | .redMushroom => "Red mushroom"
  | .reeds => "Sugar cane"
  | .cactus => "Cactus"
  | .pumpkinSouth => "Pumpkin"
  | .pumpkinWest => "Pumpkin"
  | .pumpkinNorth => "Pumpkin"
  | .pumpkinEast => "Pumpkin"

def node : Flora → String
  | .tallGrass => "default:grass_1"
  | .fern => "default:fern_1"
  | .dryBush => "default:dry_shrub"
  | .dandelion => "flowers:dandelion_yellow"
  | .rose => "flowers:rose"
  | .brownMushroom => "flowers:mushroom_brown"
  | .redMushroom => "flowers:mushroom_red"
  | .reeds => "default:papyrus"
  | .cactus => "default:cactus"
  | .pumpkinSouth => "overworld:pumpkin"
  | .pumpkinWest => "overworld:pumpkin"
  | .pumpkinNorth => "overworld:pumpkin"
  | .pumpkinEast => "overworld:pumpkin"

def tile : Flora → Nat
  | .tallGrass => 39
  | .fern => 56
  | .dryBush => 55
  | .dandelion => 13
  | .rose => 12
  | .brownMushroom => 29
  | .redMushroom => 28
  | .reeds => 73
  | .cactus => 70
  | .pumpkinSouth => 119
  | .pumpkinWest => 119
  | .pumpkinNorth => 119
  | .pumpkinEast => 119

def ofRaw? (id dataVal : Nat) : Option Flora :=
  all.find? (fun f => f.id == id && f.dataVal == dataVal)

def crossed (f : Flora) := f.id != 81 && f.id != 86

theorem ofRaw_self (f : Flora) : ofRaw? f.id f.dataVal = some f := by
  cases f <;> decide

end Flora
end Voxel
