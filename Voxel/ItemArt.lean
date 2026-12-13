import Voxel.Render
import Voxel.Tools
import Voxel.Armour

namespace Voxel.ItemArt

def bandRow : Nat := 384

def bandItems : Array String := #["default:clay_lump","default:clay_brick",
  "overworld:bowl","overworld:compass","overworld:clock","overworld:lapis_lazuli","default:snowball","carts:chest_cart","carts:detector_rail","carts:furnace_cart"]

def detectorSprite : Nat := 136
def furnaceCartSprite : Nat := 137

def spriteIndex : String → Option Nat
  | "overworld:saddle" => some 41 | "overworld:gunpowder" => some 42 | "overworld:golden_apple" => some 43
  | "overworld:cocoa_beans" => some 44 | "overworld:record_13" => some 45 | "overworld:record_cat" => some 46
  | "overworld:fishing_rod" => some 25
  | "overworld:fish_raw" => some 27 | "overworld:fish_cooked" => some 28
  | "overworld:glowstone_dust" => some 105
  | "overworld:bow" => some 101 | "overworld:arrow" => some 102 | "overworld:string" => some 103 | "overworld:feather" => some 104
  | "bucket:bucket_lava" => some 98 | "default:flint" => some 99 | "overworld:flint_and_steel" => some 100
  | "bucket:bucket_milk" => some 97
  | "mobs:leather" => some 96
  | "farming:seed_wheat" => some 21
  | "farming:wheat" => some 22
  | "farming:bread" => some 23
  | "farming:flour" => some 24
  | "redstone:wood_pressure_plate" => some 48 | "redstone:stone_pressure_plate" => some 49
  | "redstone:dust" => some 32 | "redstone:lever" => some 33 | "redstone:lamp" => some 34
  | "overworld:charcoal" => some 35
  | "default:torch" => some 36
  | "mobs:pork_raw" => some 39 | "mobs:pork_cooked" => some 40
  | "overworld:shears" => some 64 | "default:sapling" => some 65
  | "default:pine_sapling" => some 106 | "default:aspen_sapling" => some 107
  | "default:diamond" => some 63
  | "default:apple" => some 0
  | "default:stick" => some 1
  | "default:pick_wood" => some 2
  | "default:pick_stone" => some 3
  | "default:coal_lump" => some 4
  | "default:steel_ingot" => some 5
  | "bucket:bucket_empty" => some 6
  | "bucket:bucket_water" => some 7
  | "default:gold_ingot" => some 37 | "carts:powerrail" => some 38
  | "carts:rail" => some 19
  | "carts:cart" => some 20
  | "boats:boat" => some 18
  | name => do
    if let some j := bandItems.idxOf? name then return 128+j
    if let some (p,m) := Armour.identify name then return 80+4*Armour.materials.idxOf m+p.index
    let (kind,material) ← Tools.identify name
    let tier := match material with | .wood => 0 | .stone => 1 | .steel => 2 | .diamond => 3 | .gold => 4
    return match kind with
      | .shovel => 50+tier
      | .pick => if tier < 3 then 8 else 55+(tier-3)
      | .sword => if tier < 3 then 9+tier else 57+(tier-3)
      | .axe => if tier < 3 then 12+tier else 59+(tier-3)
      | .hoe => if tier < 3 then 15+tier else 61+(tier-3)

def position (i : Nat) : Nat × Nat :=
  if i ≥ 128 then (16*((i-128)%16),bandRow+96+16*((i-128)/16))
  else if i == 106 || i == 107 then (160+16*(i-106),80) else if i == 105 then (240,240) else if 101 ≤ i && i ≤ 103 then (192+16*(i-101),96) else if i == 104 then (176,208) else if 98 ≤ i && i ≤ 100 then (128+16*(i-98),208) else if i == 97 then (240,224) else if i == 96 then (224,224) else if 80 ≤ i && i < 96 then (64+16*((i-80)%8),224+16*((i-80)/8))
  else if i ≥ 18 then (16*((i-18)%16),128+16*((i-18)/16))
  else if i < 13 then (16*i,48) else if i < 17 then (144+16*(i-13),64) else (144,80)

def atPixel (x y : Nat) : Option Nat :=
  if x < 256 && bandRow+96 ≤ y && y < bandRow+128 then
    let j := 16*((y-(bandRow+96))/16)+x/16
    if j < bandItems.size then some (128+j) else none
  else if 80 ≤ y && y < 96 && 160 ≤ x && x < 192 then some (106+(x-160)/16)
  else if 240 ≤ x && x < 256 && 240 ≤ y && y < 256 then some 105
  else if 96 ≤ y && y < 112 && 192 ≤ x && x < 240 then some (101+(x-192)/16)
  else if 208 ≤ y && y < 224 && 176 ≤ x && x < 192 then some 104
  else if 208 ≤ y && y < 224 && 128 ≤ x && x < 176 then some (98+(x-128)/16)
  else if 224 ≤ y && y < 256 && 64 ≤ x && x < 192 then some (80+8*((y-224)/16)+(x-64)/16)
  else if 224 ≤ y && y < 240 && 240 ≤ x && x < 256 then some 97
  else if 224 ≤ y && y < 240 && 224 ≤ x && x < 240 then some 96
  else if 128 ≤ y && y < 176 then some (18+16*((y-128)/16)+x/16)
  else if 48 ≤ y && y < 64 && x < 208 then some (x/16)
  else if 64 ≤ y && y < 80 && 144 ≤ x && x < 208 then some (13+(x-144)/16)
  else if 80 ≤ y && y < 96 && 144 ≤ x && x < 160 then some 17
  else none

def heldIndex (name : String) (cast : Bool) : Option Nat :=
  if cast && name == "overworld:fishing_rod" then some 26 else spriteIndex name

def pixel (index x y : Nat) : RGB × UInt8 := Id.run do
  let clear := (rgb 0 0 0, (0 : UInt8))
  if 41 ≤ index && index ≤ 46 then
    let dx := (x:Int)-7; let dy := (y:Int)-8
    let r := dx*dx+dy*dy
    let visible := match index with
      | 41 => 2 ≤ x && x ≤ 13 && 3 ≤ y && y ≤ 11 && (y ≥ 6 || x < 5 || x > 10)
      | 42 => y ≥ 5 && y ≤ 13 && dx.natAbs < y-3
      | 43 => r ≤ 32 || (x == 8 && 1 ≤ y && y ≤ 4)
      | 44 => (r ≤ 32 && 3 < x+y && (x+y)%5 != 0)
      | _ => 2 ≤ r && r ≤ 45
    let paint := match index with
      | 41 => rgb 148 79 40 | 42 => rgb 92 93 91 | 43 => rgb 235 184 45 | 44 => rgb 124 76 45
      | _ => if r > 9 then rgb 40 42 43 else if index == 45 then rgb 215 176 52 else rgb 115 186 79
    return if visible then (shade paint (87+(3*x+y)%15),255) else clear
  if index == 135 || index == furnaceCartSprite then
    if y >= 8 && y <= 13 && x >= 2 && x <= 13 then return (if y == 8 then rgb 166 165 157 else rgb 100 104 105,255)
    if 3 <= x && x <= 12 && 3 <= y && y <= 7 then return (if index == furnaceCartSprite then (if y == 6 then rgb 45 45 45 else rgb 128 128 128) else if y == 6 then rgb 74 51 28 else rgb 162 112 53,255)
    return clear
  if index == 134 then
    let dx := (x:Int)-8; let dy := (y:Int)-8
    if dx*dx+dy*dy > 35 then return clear
    return (if dx+dy > 4 then rgb 163 184 205 else if dx+dy < -3 then rgb 253 254 255 else rgb 220 229 235,255)
  if index == 128 then

    let dx := (x : Int)-8; let dy := (y : Int)-9
    if 3*dx*dx+4*dy*dy > 110 then return clear
    return (if dx+dy < -3 then rgb 186 192 206 else if dx+dy > 4 then rgb 120 126 140 else rgb 156 162 177,255)
  if index == 133 then
    let dx := (x:Int)-7; let dy := (y:Int)-8
    if dx*dx + 2*dy*dy > 40 then return clear
    return (shade (rgb 43 76 161) (85+(x*5+y*3)%27),255)
  if index == 130 then

    if y < 7 || y > 12 then return clear
    let edge := if y == 7 then 1 else y-7
    if x < edge || x > 15-edge then return clear
    return (if y == 7 then rgb 92 62 32 else if (x+y)%4 == 0 then rgb 120 82 44 else rgb 152 108 60,255)
  if index == 131 || index == 132 then

    let dx := (x : Int)-7; let dy := (y : Int)-7
    let r := dx*dx+dy*dy
    if r > 42 then return clear
    if r > 30 then return (if index == 131 then rgb 140 144 150 else rgb 214 168 40,255)
    if index == 131 then
      if dx == 0 && dy < 0 && dy > -5 then return (rgb 200 30 30,255)
      if dx == 0 && dy ≥ 0 && dy < 5 then return (rgb 60 60 70,255)
      return (rgb 222 222 214,255)
    return (if dy < 0 then rgb 120 170 230 else rgb 40 40 90,255)
  if index == 129 then

    if y < 5 || y > 11 || x < 2 || x > 13 then return clear
    if y < 7 then return (rgb 196 104 80,255)
    return (if (x+y)%5 == 0 then rgb 120 54 40 else rgb 160 74 55,255)
  if index == 25 || index == 26 then
    let pole := 2 ≤ x && x ≤ 14 && 1 ≤ y && y < 15 && 15 ≤ x+y && x+y ≤ 17
    let grip := 4 ≤ x && x ≤ 7 && 10 ≤ y && y ≤ 13
    if pole || grip then return (if grip then rgb 103 70 37 else rgb 157 109 58,255)
    if index == 25 && ((x == 14 && 3 ≤ y && y ≤ 9) || (x+y == 23 && 9 ≤ y && y ≤ 13)) then
      return (rgb 171 181 181,255)
    return clear
  if index == 27 || index == 28 then
    let body := 2 ≤ x && x ≤ 11 && 4 ≤ y && y ≤ 14 && 12 ≤ x+y && x+y ≤ 21
    let tail := 10 ≤ x && x ≤ 14 && 1 ≤ y && y ≤ 5 && x ≤ 10+y
    if !body && !tail then return clear
    if x == 4 && y == 11 then return (rgb 31 34 34,255)
    let base := if index == 27 then rgb 108 144 153 else rgb 169 123 76
    return (shade base (76+(2*x+3*y)%45),255)
  if index == 105 then
    if (x : Int)-7 > (y : Int)-3 || (7:Int)-x > (y:Int)-4 || x < 2 || x > 13 || y > 13 then return clear
    return (shade (rgb 227 180 69) (82+(x*3+y)%32),255)
  if 101 ≤ index && index ≤ 104 then
    let edge := if y < 8 then y/2 else (15-y)/2
    let visible := match index with
      | 101 => x == 4 || x == 5+2*edge || x == 6+2*edge
      | 102 => x+y == 15 || (x ≥ 11 && y ≤ 4 && x+y ≥ 14) || (x ≤ 3 && y ≥ 12)
      | 103 => (x+2*y)%11 == 0 && x > 1 && x < 14
      | _ => x+y == 15 || (x ≥ 4 && y < 12 && 12 ≤ x+y && x+y ≤ 19 && (x+y)%3 != 0)
    let paint := if index == 101 && x != 4 || index == 102 && x+y == 15 then rgb 129 81 36 else rgb 217 214 196
    return if visible then (paint,255) else clear
  if index == 64 then
    let left := (x : Int)-4; let right := (x : Int)-10; let dy := (y : Int)-11
    if 3 < left*left+dy*dy && left*left+dy*dy < 10 || 3 < right*right+dy*dy && right*right+dy*dy < 10 then
      return (rgb 124 61 45,255)
    if 1 < y && y < 10 && (x == 4+y/2 || x == 10-y/2) then return (rgb 209 213 207,255)
    return clear
  if index == 65 then
    if 10 ≤ y && y < 16 && (x == 7 || x == 8) then return (rgb 99 73 44,255)
    let dx := ((x : Int)-7).natAbs
    if 2 ≤ y && y ≤ 11 && dx ≤ min (y/2) (13-y) && (2*x+y)%5 != 0 then return (rgb 77 142 53,255)
    return clear
  if index == 96 then
    let edge := if y < 5 then 3 else if y < 11 then 5 else 4
    return if 2 ≤ y && y < 15 && edge ≤ x && x ≤ 15-edge then (rgb (132+3*(x%3)) 78 47,255) else clear
  if 80 ≤ index && index < 96 then
    let visible := match (index-80)%4 with
      | 0 => 2 ≤ x && x < 14 && 2 ≤ y && (y < 8 || (y < 12 && (x < 5 || x ≥ 11)))
      | 1 => 1 ≤ x && x < 15 && 2 ≤ y && y < 14 && (y > 4 || x < 6 || x > 9) && (y < 7 || (3 ≤ x && x < 13))
      | 2 => 3 ≤ x && x < 13 && 1 ≤ y && y < 15 && (y < 5 || x < 7 || x ≥ 9)
      | _ => 1 ≤ x && x < 15 && 5 ≤ y && y < 14 && (x < 7 || x ≥ 9) && (y ≥ 11 || (3 ≤ x && x < 13))
    let tint := match (index-80)/4 with | 0 => rgb 153 93 57 | 1 => rgb 213 215 219 | 2 => rgb 244 206 70 | _ => rgb 72 210 211
    return if visible then (shade tint (if x < 5 || y < 5 then 100 else if x > 10 then 68 else 84),255) else clear
  if index == 48 || index == 49 then
    let dx := ((x:Int)-7).natAbs
    let dy := ((y:Int)-8).natAbs
    if dx+2*dy > 8 then return clear
    let grain := (2*x+y)%6
    return (if index == 48 then rgb (146+grain*4) (105+grain*3) 63 else rgb (118+grain*3) (119+grain*3) (117+grain*3),255)
  if index == 39 || index == 40 then
    if x < 2 || x > 13 || y < 3 || y > 13 || x+y < 9 || x+y > 22 || x > y+7 then return clear
    if y < 5 || x == 2 || x+y > 20 then return (rgb 231 180 140,255)
    return (if index == 39 then rgb (201+8*(y%3)) 91 91 else rgb (133+8*(y%3)) 77 47,255)
  if index == 36 then
    if 6 ≤ x && x ≤ 9 && 1 ≤ y && y ≤ 6 then
      return (if y ≤ 2 || (x == 7 && y < 5) then rgb 255 246 155 else if y < 5 then rgb 255 188 48 else rgb 219 112 29,255)
    if (x == 7 || x == 8) && 7 ≤ y && y ≤ 14 then return (if x == 7 then rgb 166 118 57 else rgb 107 69 36,255)
    return clear
  if index == 18 then
    if y < 5 || y > 12 || x < (y-5)/2 || x > 15-(y-5)/2 then return clear
    if y < 8 && x > 1 && x < 14 then return (rgb 97 67 42,255)
    return (if (x+3*y)%6 < 2 then rgb 128 85 45 else rgb 175 125 67,255)
  if index == 37 then
    if x < 2 || x > 13 || y < 6 || y > 11 || x+y < 10 || x+y > 22 then return clear
    return (if y < 8 then rgb 255 237 133 else rgb 207 149 48,255)
  if index == 38 then
    if (x == 3 || x == 4 || x == 11 || x == 12) && y > 0 && y < 15 then return (rgb 234 199 72,255)
    if 5 ≤ x && x ≤ 10 && (y == 3 || y == 7 || y == 12) then return (rgb 152 47 33,255)
    return clear
  if index == detectorSprite then

    if (x == 3 || x == 4 || x == 11 || x == 12) && y > 0 && y < 15 then return (rgb 192 194 195,255)
    if 5 ≤ x && x ≤ 10 && 5 ≤ y && y ≤ 10 then
      return (if x == 5 || x == 10 || y == 5 || y == 10 then rgb 49 0 0 else if (x+y)%3 == 0 then rgb 82 0 0 else rgb 104 22 18,255)
    if x ≥ 2 && x ≤ 13 && (y == 2 || y == 13) then return (rgb 136 91 50,255)
    return clear
  if index == 19 then
    if (x == 3 || x == 4 || x == 11 || x == 12) && y > 0 && y < 15 then return (rgb 192 194 195,255)
    if x ≥ 2 && x ≤ 13 && (y == 3 || y == 7 || y == 12) then return (rgb 136 91 50,255)
    return clear
  if index == 20 then
    if y ≥ 5 && y < 12 && x ≥ 2+(y-5)/3 && x < 14-(y-5)/3 then
      return (if y == 5 then rgb 209 214 217 else rgb 104 113 118,255)
    if y == 12 && (x == 4 || x == 10) then return (rgb 46 47 48,255)
    return clear
  if index == 24 then

    if y == 2 || y == 3 then
      return if 5 ≤ x && x ≤ 10 then (rgb 231 222 192,255) else clear
    if y == 4 then return if 5 ≤ x && x ≤ 10 then (rgb 141 97 48,255) else clear
    let edge := if y ≤ 6 then 5 else if y ≤ 8 then 3 else if y ≤ 12 then 2 else 4
    if y < 5 || y > 14 || x < edge || x > 15-edge then return clear
    if x == edge || x == 15-edge || y == 14 then return (rgb 141 125 98,255)
    return (if x+y ≤ 12 then rgb 249 241 216 else if x ≥ 9 && (x+y)%3 == 1 then rgb 190 170 139 else rgb 222 207 177,255)
  if index == 21 then
    if 3 ≤ x && x ≤ 12 && 3 ≤ y && y ≤ 12 && (x+2*y)%5 < 2 then return (rgb 93 137 39,255)
    return clear
  if index == 22 then
    if 2 ≤ x && x ≤ 13 && 1 ≤ y && y ≤ 14 && (x+y == 15 || (y < 10 && x+y ≥ 13 && x+y ≤ 17 && y%3 != 0)) then return (rgb 213 171 66,255)
    return clear
  if index == 23 then
    let dx := (x:Int)-8; let dy := (y:Int)-8
    if 2*dx*dx+4*dy*dy+3*dx*dy < 85 then return (if (x+y)%5 == 1 then rgb 212 146 64 else rgb 171 106 40,255)
    return clear
  if index == 32 then
    if 4 ≤ x && x ≤ 12 && y ≥ 13-(2*min (x-4) (12-x)) && y ≤ 13 then
      return (if (x+y)%4 == 0 then rgb 233 61 42 else rgb 167 32 30,255)
    return clear
  if index == 33 then
    if 3 ≤ x && x ≤ 12 && 11 ≤ y && y ≤ 13 then return (rgb 124 126 119,255)
    if y ≥ 2 && y ≤ 11 && x+y ≥ 14 && x+y ≤ 16 then return (rgb 174 125 72,255)
    return clear
  if index == 34 then
    if x < 3 || 12 < x || y < 3 || 13 < y then return clear
    if x == 3 || x == 12 || y == 3 || y ≥ 12 then return (rgb 84 75 59,255)
    return (if (x+y)%5 == 0 then rgb 255 246 168 else rgb 227 166 70,255)
  if index == 0 then
    if y ≤ 3 && x ≥ 8 && x ≤ 10 && x+y ≥ 10 && x+y ≤ 12 then return (rgb 95 74 39,255)
    let dx := (x : Int)-7
    let dy := (y : Int)-9
    if dx*dx + dy*dy > 32 || y < 4 || (x == 7 && (y == 4 || y == 14)) then return clear
    return (if x == 4 && (y == 6 || y == 7) then rgb 255 192 162
            else if x > 9 || y > 11 then rgb 154 36 31 else rgb 223 62 48,255)
  if index == 4 || index == 35 then
    let dx := (x : Int)-7
    let dy := (y : Int)-8
    if 3*dx*dx+2*dy*dy+dx*dy > 99 || y < 2 then return clear
    let g := (2*x+5*y+x*y)%12
    if x+y < 11 then return (rgb 76 78 80,255)
    if g < 4 || x+y ≥ 20 then return (rgb 24 26 28,255)
    return (rgb 42 44 47,255)
  if index == 5 then
    if y < 3 || y > 12 || x+y < 8 || x+y > 24 || x > 14 || x < 1 then return clear
    return (if y < 6 then rgb 225 227 229 else if x+y > 19 || y > 9 then rgb 121 126 132 else rgb 172 178 182,255)
  if index == 99 then return if x+y ≥ 9 && x+y ≤ 18 && x ≥ 3 && x ≤ 11 && y ≥ 2 && y ≤ 12 then (rgb 62 61 70,255) else clear
  if index == 100 then return if (x ≥ 2 && x < 6 && y > 6 && y < 13) || (x+y ≥ 12 && x+y ≤ 15 && y < 12) then (rgb 117 121 125,255) else clear
  if index == 6 || index == 7 || index == 97 || index == 98 then
    let edge := if y < 6 then 1 else if y < 11 then 2 else 3
    if y < 3 || y > 13 || x < edge || x > 15-edge then return clear
    if y == 3 || x == edge || x == 15-edge || y == 13 then return (rgb 62 68 76,255)
    if y ≤ 6 then return (if index == 98 then rgb 255 133 21 else if index == 7 then rgb 50 111 213 else if index == 97 then rgb 243 240 222 else rgb 97 102 105,255)
    return (if x < 6 then rgb 207 216 224 else if x > 9 then rgb 111 123 132 else rgb 162 173 181,255)
  if index == 63 then
    if y < 2 || y > 13 || x < 2 || x > 13 || x+y < 8 || x+y > 23 ||
        (y > 7 && (x < y-6 || x+y > 21)) then return clear
    return (if x+y < 14 then rgb 167 255 246 else rgb 44 198 206,255)
  let shovel := 50 ≤ index && index ≤ 54
  let tier := if shovel then index-50 else if index ≥ 55 then 3+(index-55)%2
              else if index < 4 then index-2 else if index == 8 then 2 else (index-9)%3
  let shape := if index ≥ 55 then #[8,9,12,15][(index-55)/2]?.getD index else index
  let head := if shape == 1 then false
    else if shovel then 8 ≤ x && x ≤ 14 && 1 ≤ y && y ≤ 7 && x+y ≥ 12 && x+y ≤ 18 &&
      x ≥ y+4
    else if shape < 9 then x ≥ 4 && x ≤ 14 &&
      ((y == 2 && x ≤ 10) || (y == 3 && x ≥ 7) || (x+y ≥ 15 && x ≥ 12 && y ≥ 3 && y ≤ 6))
    else if shape < 12 then (6 ≤ x && x < 15 && 1 ≤ y && x+y ≥ 14 && x+y ≤ 17) ||
      (3 ≤ x && x ≤ 8 && y == x+3)
    else if shape < 15 then x ≥ 8 && y ≥ 2 && y ≤ 8 && x ≤ 14 && x+y > 12 && x+y < 21
    else y ≥ 2 && y ≤ 4 && x ≥ 6 && x ≤ 12 && x+y ≥ 10
  if head then
    let mat := if tier == 0 then rgb 165 119 67 else if tier == 1 then rgb 138 146 151 else if tier == 2 then rgb 214 220 222
               else if tier == 3 then rgb 85 229 224 else rgb 247 209 61
    return (shade mat (if (x+2*y)%4 == 0 then 78 else 100),255)
  if x ≥ 2 && x ≤ (if index == 1 then 13 else 11) && x+y ≥ 14 && x+y ≤ 16 then
    return (if x+y == 14 then rgb 178 132 76 else rgb 104 70 43,255)
  return clear

end Voxel.ItemArt
