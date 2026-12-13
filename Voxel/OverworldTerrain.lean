import Std

namespace Voxel.OverworldTerrain

private def sample (seed : Nat) (x z : Int) : Int :=
  let n := seed.toUInt64 + x.toInt64.toUInt64*0x9e3779b97f4a7c15 + z.toInt64.toUInt64*0xbf58476d1ce4e5b9
  let a := (n ^^^ (n >>> 30))*0xbf58476d1ce4e5b9
  let b := (a ^^^ (a >>> 27))*0x94d049bb133111eb
  ((b ^^^ (b >>> 31)).toNat % 256 : Nat)

private def noise (seed : Nat) (x z scale : Int) : Int :=
  let a := x/scale
  let b := z/scale
  let u := x%scale
  let v := z%scale
  let row := fun j => (scale-u)*sample seed a j + u*sample seed (a+1) j
  ((scale-v)*row b + v*row (b+1))/(scale*scale)

inductive Biome where | meadow | woodland | highlands deriving Repr, BEq, Inhabited

private def classify (climate : Int) : Biome :=
  if climate < 100 then .meadow else if climate < 153 then .woodland else .highlands

def biome (seed : Nat) (x z : Int) : Biome := classify (noise (seed+1) x z 48)

private def starterDistance (x z : Int) : Int := max x.natAbs z.natAbs

private def heightAt (seed : Nat) (x z climate : Int) : Int :=
  let relief := noise (seed+31) x z 22
  let raw := (relief-100)/30 + max 0 (climate-125)/7
  let ridge := ((x % 30 - 15).natAbs + ((z+5) % 26 - 13).natAbs)/5
  let old := (ridge : Int)-1
  let blend := min 16 (max 0 (starterDistance x z - 13))
  (old*(16-blend) + raw*blend)/16

def height (seed : Nat) (x z : Int) := heightAt seed x z (noise (seed+1) x z 48)

inductive Material where | air | grass | dirt | stone | trunk | leaves | gravel | bedrock | lava
  | coal | iron | redstone | gold | diamond
  deriving Repr, BEq, Inhabited

structure Column where
  ground : Int
  biome : Biome
  tree : Bool
  treeFloor : Int
  treeX : Nat
  treeZ : Nat
  pathDist : Int
  pathFloor : Int
  crossDist : Int
  crossFloor : Int
  deepDist : Int
  deepFloor : Int
  vein : Material
  veinDepth : Int
  gravel : Bool
  starter : Bool
  deriving Inhabited

def column (seed : Nat) (x z : Int) : Column := Id.run do
  let climate := noise (seed+1) x z 48
  let kind := classify climate
  let cx := x/8
  let cz := z/8
  let tx := 8*cx+2+sample (seed+47) cx cz%4
  let tz := 8*cz+2+sample (seed+53) cx cz%4
  let dx := (x-tx).natAbs
  let dz := (z-tz).natAbs
  let (tree,base) := if dx ≤ 2 && dz ≤ 2 then Id.run do
    let center := noise (seed+1) tx tz 48
    let spacing : Int := match classify center with | .woodland => 1 | .meadow => 6 | .highlands => 12
    return (sample (seed+59) cx cz%spacing == 0,heightAt seed tx tz center)
  else (false,0)
  let oreCode := sample (seed+83) cx cz
  let nearVein := (x-(8*cx+1+sample (seed+89) cx cz%5)).natAbs +
    (z-(8*cz+1+sample (seed+97) cx cz%5)).natAbs ≤ 2
  let vein := if !nearVein then Material.stone else if oreCode < 115 then .coal else if oreCode < 202 then .iron
    else if oreCode < 229 then .redstone else if oreCode < 249 then .gold else .diamond
  let depth := sample (seed+101) cx cz
  let veinDepth := match vein with
    | .coal => 5-depth%24 | .iron => -(depth%22)-4 | .diamond => -30+depth%5 | _ => -28+depth%10
  let offset := (seed%97 : Int)
  let xBend := noise (seed+61) 0 z 14/15
  let zBend := noise (seed+67) x 0 17/15
  let along := (((z+offset)%88)-44).natAbs

  let floor := -19 + max 0 (28-(along : Int)) + xBend/5
  let deep := -30 + ((((x+offset)%84)-42).natAbs : Int)/3
  return {
    ground := heightAt seed x z climate, biome := kind, tree, treeFloor := base, treeX := dx, treeZ := dz,
    pathDist := (((x+xBend+offset)%36)-18).natAbs, pathFloor := floor,
    crossDist := (((z+zBend+offset)%39)-19).natAbs, crossFloor := -19+xBend/4,
    deepDist := (((x+z/2+zBend+offset)%44)-22).natAbs, deepFloor := deep,
    vein, veinDepth, gravel := noise (seed+79) x z 8 > 146, starter := starterDistance x z ≤ 13}

private def tunnel (distance floor y : Int) : Bool :=
  distance ≤ 3 && floor ≤ y && y ≤ floor+4-distance/2

def cell (c : Column) (y : Int) : Material :=
  if y ≤ -32 then .bedrock
  else if y > c.ground then
    let dy := y-c.treeFloor
    if c.tree && c.treeX == 0 && c.treeZ == 0 && 1 ≤ dy && dy ≤ 4 then .trunk
    else if c.tree && c.treeX ≤ 2 && c.treeZ ≤ 2 && 3 ≤ dy && dy ≤ 5 &&
      c.treeX+c.treeZ ≤ (if dy == 5 then 2 else 3) then .leaves
    else .air
  else if (!c.starter || y < -8) &&
    (tunnel c.pathDist c.pathFloor y || tunnel c.crossDist c.crossFloor y ||
      tunnel c.deepDist c.deepFloor y) then
    if y ≤ -28 then .lava else .air
  else if y == c.ground then if c.biome == .highlands && c.ground > 10 then .stone else .grass
  else if y ≥ c.ground-2 then .dirt
  else if c.gravel && ((c.pathDist ≤ 4 && y == c.pathFloor-1) ||
    (c.crossDist ≤ 4 && y == c.crossFloor-1) || (c.deepDist ≤ 4 && y == c.deepFloor-1)) then .gravel
  else if c.veinDepth ≤ y && y ≤ c.veinDepth+1 then c.vein else .stone

theorem bedrock_below (c : Column) (y : Int) (h : y ≤ -32) : cell c y = .bedrock := by
  simp [cell,h]

end Voxel.OverworldTerrain
