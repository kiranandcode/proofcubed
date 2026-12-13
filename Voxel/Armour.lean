namespace Voxel.Armour

inductive Piece where | helmet | chestplate | leggings | boots deriving BEq, DecidableEq, Repr, Inhabited
inductive Material where | leather | iron | gold | diamond deriving BEq, DecidableEq, Repr, Inhabited

def pieces := [Piece.helmet,.chestplate,.leggings,.boots]
def materials := [Material.leather,.iron,.gold,.diamond]
def Piece.index : Piece → Nat | .helmet => 0 | .chestplate => 1 | .leggings => 2 | .boots => 3
def Piece.key : Piece → String | .helmet => "helmet" | .chestplate => "chestplate" | .leggings => "leggings" | .boots => "boots"
def Material.key : Material → String | .leather => "leather" | .iron => "iron" | .gold => "gold" | .diamond => "diamond"
def Material.ingredient : Material → String
  | .leather => "mobs:leather" | .iron => "default:steel_ingot" | .gold => "default:gold_ingot" | .diamond => "default:diamond"

def name (p : Piece) (m : Material) := "armour:" ++ m.key ++ "_" ++ p.key

def identify (s : String) : Option (Piece × Material) := do
  let [m,p] := (← s.dropPrefix? "armour:").toString.splitOn "_" | none
  return (← pieces.find? (fun v => v.key == p), ← materials.find? (fun v => v.key == m))

def Piece.points : Piece → Nat | .helmet | .boots => 3 | .chestplate => 8 | .leggings => 6

def maxDamage (p : Piece) (m : Material) : Nat :=
  let base := match p with | .helmet => 11 | .chestplate => 16 | .leggings => 15 | .boots => 13
  base * (match m with | .leather => 3 | .gold => 6 | .iron => 12 | .diamond => 24)

def durability (s : String) := ((identify s).map fun (p,m) => maxDamage p m + 1).getD 0

def shape (p : Piece) (m : Material) : List (List String) :=
  let a := m.ingredient
  match p with
  | .helmet => [[a,a,a],[a,"",a]]
  | .chestplate => [[a,"",a],[a,a,a],[a,a,a]]
  | .leggings => [[a,a,a],[a,"",a],[a,"",a]]
  | .boots => [[a,"",a],[a,"",a]]

end Voxel.Armour
