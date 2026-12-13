import Voxel.NativeCanvas
import Voxel.ChestItems
import Voxel.FurnaceItems

namespace Voxel.WorkbenchHUD
open Geometry Native Crafting

def itemName (s : Stack) : String :=
  if s.count == 0 then "Empty" else
  match s.name with
  | "carts:detector_rail" => "Detector rail"
  | "carts:rail" => "Rail"
  | "carts:furnace_cart" => "Minecart with Furnace"
  | "carts:cart" => "Minecart"
  | "boats:boat" => "Boat"
  | "default:torch" => "Torch"
  | "default:tree" => "Log"
  | "default:wood" => "Planks"
  | "default:pick_wood" => "Wooden pickaxe"
  | "default:pick_stone" => "Stone pickaxe"
  | "default:coal_lump" => "Coal"
  | "overworld:shears" => "Shears" | "default:sapling" => "Oak sapling"
  | "default:pine_sapling" => "Spruce sapling" | "default:aspen_sapling" => "Birch sapling"
  | "default:pine_tree" | "default:aspen_tree" => "Log"
  | "default:pine_needles" | "default:aspen_leaves" => "Leaves"
  | "default:steel_ingot" => "Steel ingot" | "default:gold_ingot" => "Gold ingot" | "carts:powerrail" => "Powered rail"
  | "bucket:bucket_empty" => "Bucket"
  | "overworld:saddle" => "Saddle" | "overworld:gunpowder" => "Gunpowder" | "overworld:golden_apple" => "Golden apple"
  | "overworld:cocoa_beans" => "Cocoa beans" | "overworld:record_13" => "Music disc - 13" | "overworld:record_cat" => "Music disc - Cat"
  | "overworld:fishing_rod" => "Fishing rod" | "overworld:fish_raw" => "Raw fish" | "overworld:fish_cooked" => "Cooked fish"
  | "overworld:glowstone_dust" => "Glowstone dust"
  | "bucket:bucket_lava" => "Lava bucket" | "default:flint" => "Flint" | "overworld:flint_and_steel" => "Flint and steel"
  | "bucket:bucket_water" => "Water bucket"
  | "overworld:charcoal" => "Charcoal"
  | "mobs:pork_raw" => "Raw porkchop" | "mobs:pork_cooked" => "Cooked porkchop"
  | "bucket:bucket_milk" => "Milk bucket"
  | "overworld:bow" => "Bow" | "overworld:arrow" => "Arrow" | "overworld:string" => "String" | "overworld:feather" => "Feather"
  | "mobs:leather" => "Leather"
  | "default:apple" => "Apple"
  | "farming:bread" => "Bread"
  | "farming:flour" => "Flour"
  | "farming:wheat" => "Wheat"
  | "farming:seed_wheat" => "Wheat Seeds"
  | "default:stick" => "Stick" | "default:diamond" => "Diamond"
  | n =>
    if let some (p,m) := Armour.identify n then m.key.capitalize ++ " " ++ p.key
    else if let some (kind,material) := Tools.identify n then
      let noun := match kind with | .pick => "pickaxe" | .sword => "sword" | .axe => "axe" | .hoe => "hoe" | .shovel => "shovel"
      let prefixName := match material with | .wood => "Wooden " | .stone => "Stone " | .steel => "Steel " | .gold => "Golden " | .diamond => "Diamond "
      prefixName ++ noun
    else if let some b := Workbench.blockFor n then blockName b else ((n.splitOn ":").getLast?.getD n).replace "_" " "

def stackIcon (v : Canvas) (buf : ByteArray) (x y : Float) (s : Stack) : ByteArray := Id.run do
  if s.count == 0 then return buf
  if let some b := Workbench.blockFor s.name then return icon v buf x y b
  if let some uv := itemSpriteUV s.name then
    let mut out := rect v buf (x-7) y 14 14 uv
    let d := Slots.durability s.name
    if d > 0 && s.wear > 0 then
      out := rect v out (x-6) (y+13) 12 1.5 (swatch 0)
      out := rect v out (x-6) (y+13) (12*(d-s.wear).toFloat/d.toFloat) 1.5 (swatch 3)
    return out
  return label v buf (x-6) (y+3) ((itemName s).take 3).toString 0.63

private def countLabel (v : Canvas) (buf : ByteArray) (x y : Float) (s : Stack) : ByteArray :=
  if s.count < 2 then buf else
    let n := toString s.count
    label v buf (x-n.length.toFloat*4) y n 0.68

private def slot (v : Canvas) (buf : ByteArray) (x y : Float) (s : Stack) (selected : Bool) : ByteArray :=
  let out := rect v buf x y 19 19 (swatch 0)
  let out := rect v out x y 18 18 (swatch 19)
  let out := rect v out (x+1) (y+1) 17 17 (swatch (if selected then 17 else 18))
  let out := stackIcon v out (x+9.5) (y+1.5) s
  countLabel v out (x+18) (y+13) s

private def origin (width : Nat) (left : Float) (id : Nat) : Float × Float :=
  if id < 9 then (left+13+(id%9).toFloat*20, 166)
  else if id < 36 then (left+13+(id%9).toFloat*20,99+((id-9)/9).toFloat*20)
  else if id < 45 then
    (left+(if width == 3 then 26 else 105)+((id-36)%3).toFloat*20,
     (if width == 3 then 25 else 37)+((id-36)/3).toFloat*20)
  else if id == 45 then (left+(if width == 3 then 132 else 168),if width == 3 then 45 else 47)
  else if id == 46 then (left+177,187) else (left+13,15+(id-47).toFloat*19)

private def chestCellOrigin (left : Float) (id : Nat) : Float × Float :=
  let x := left+13+(id%9).toFloat*20
  if id ≥ 36 then (x,28+((id-36)/9).toFloat*20)
  else if id < 9 then (x,172)
  else (x,106+((id-9)/9).toFloat*20)

private def chestOrigin (large : Bool) (left : Float) (id : Nat) : Float × Float :=
  if !large then chestCellOrigin left id else
    let x := left+13+(id%9).toFloat*20
    if id ≥ 36 then (x,15+((id-36)/9).toFloat*20)
    else if id < 9 then (x,213)
    else (x,148+((id-9)/9).toFloat*20)

def dispenserSlot (id : Nat) : Nat × Nat :=
  if id < 9 then (8+18*id,142)
  else if id < 36 then (8+18*(id%9),84+18*((id-9)/9))
  else (62+18*((id-36)%3),17+18*((id-36)/3))

private def dispenserScale : Float := 20/18
private def dispenserTop := (240-166*dispenserScale)/2
private def dispenserLeft (left : Float) := left+103-88*dispenserScale

private def storageOrigin (window : Chests.View) (left : Float) (id : Nat) : Float × Float :=
  match window with
  | .dispenser _ =>
    let (x,y) := dispenserSlot id
    (dispenserLeft left+(x.toFloat-1)*dispenserScale,dispenserTop+(y.toFloat-1)*dispenserScale)
  | _ => chestOrigin window.large left id

private def panel (v : Canvas) (left top bottom : Float) (width : Float := 206) : ByteArray :=
  let out := rect v ByteArray.empty left top width (bottom-top) (swatch 20)
  let out := rect v out (left+2) (top+2) (width-4) (bottom-top-4) (swatch 19)
  let out := rect v out (left+2) (top+2) (width-6) (bottom-top-6) (swatch 0)
  rect v out (left+4) (top+4) (width-8) (bottom-top-8) (swatch 17)

private def openStorage (s : Session) : Option (Chests.View × Array Stack) := do
  if let some i := s.openCart then
    let cart ← s.carts[i]?
    return (.single cart.cell, ← cart.cargo)
  let p ← s.openChest
  let view := s.chestView p
  return (view,view.read s.chests)

private def chestPanel (s : Session) (window : Chests.View) (contents : Array Stack) (v : Canvas) : ByteArray := Id.run do
  let left := (v.w-206)/2
  let large := window.large
  let mut out := match window with
    | .dispenser _ =>
      let x := dispenserLeft left
      let buf := panel v x dispenserTop (240-dispenserTop) (176*dispenserScale)
      let buf := label v buf (x+60*dispenserScale) (dispenserTop+6*dispenserScale) "DISPENSER" 0.85 0.24
      label v buf (x+8*dispenserScale) (dispenserTop+72*dispenserScale) "INVENTORY" 0.75 0.24
    | _ =>
      let buf := panel v left (if large then 1 else 12) (if large then 237 else 202)
      let buf := label v buf (left+13) (if large then 6 else 18) (if large then "LARGE CHEST" else if s.openCart.isSome then "MINECART" else "CHEST") 0.85 0.24
      label v buf (left+13) (if large then 138 else 96) "INVENTORY" 0.75 0.24
  let pack := Workbench.layout s
  for i in [:36+contents.size] do
    let (x,y) := storageOrigin window left i
    let item := if i < 36 then pack.slots[i]?.getD {} else contents[i-36]?.getD {}
    out := slot v out x y item (i == pack.hotbar)
  return out

private def furnaceCellOrigin (left : Float) (id : Nat) : Float × Float :=
  if id < 36 then chestCellOrigin left id else
  if id == 36 then (left+40,30) else if id == 37 then (left+40,69) else (left+132,49)

private def furnacePanel (s : Session) (p : Pos) (v : Canvas) : ByteArray := Id.run do
  let left := (v.w-206)/2
  let state := Furnaces.get s.furnaces p
  let pack := Workbench.layout s
  let mut out := panel v left 12 202
  out := label v out (left+13) 18 "FURNACE" 0.85 0.24
  out := label v out (left+13) 38 "INPUT" 0.70 0.24
  out := label v out (left+13) 77 "FUEL" 0.72 0.24
  out := label v out (left+130) 37 "RESULT" 0.72 0.24
  let slots := #[state.input,state.fuel,state.output]
  for i in [:39] do
    let (x,y) := furnaceCellOrigin left i
    let stack := if i < 36 then pack.slots[i]?.getD {} else slots[i-36]?.getD {}
    out := slot v out x y stack (i == pack.hotbar)

  let heat := (min state.burn state.burnTotal)*13/(max 1 state.burnTotal)
  for row in [:13] do
    let mask := (#[8,8,24,26,58,60,124,126,126,126,124,60,24][row]?).getD 0
    for col in [:7] do
      if mask.testBit (6-col) then
        let tint := if row+heat < 13 then 2 else if row > 8 && col ≥ 2 && col ≤ 4 then 10 else 16
        out := rect v out (left+46+col.toFloat) (52+row.toFloat) 1 1 (swatch tint)
  let duration := Furnaces.duration state.input.name
  let cooked := min duration state.cook
  for col in [:26] do
    let h := if col < 18 then 4 else 2*(26-col)
    let tex := swatch (if col*duration < 26*cooked then 10 else 2)
    out := rect v out (left+84+col.toFloat) (59-h.toFloat/2) 1 h.toFloat tex
  out := label v out (left+13) 96 "INVENTORY" 0.75 0.24
  return out

def draw (s : Session) (width : Float) : ByteArray := Id.run do
  let v : Canvas := ⟨width,240⟩
  if let some (view,cells) := openStorage s then return chestPanel s view cells v
  if let some p := s.openFurnace then return furnacePanel s p v
  let w := Workbench.layout s
  let left := (width-206)/2
  let bottom : Float := if w.overflow.isEmpty then 193 else 212
  let mut out := panel v left 9 bottom
  let gridWidth := Workbench.gridWidth s
  if gridWidth == 2 then out := rect v out (left+34) 15 66 72 (swatch 20)
  if gridWidth == 2 then
    for piece in Armour.pieces do
      let i := piece.index
      let (x,y) := origin gridWidth left (47+i)
      let stack := s.armour[i]?.getD {}
      out := slot v out x y stack false
      if stack.count == 0 then out := rect v out (x+1) (y+1) 17 17 (armourSlotUV piece)
  let heading := if gridWidth == 3 then "CRAFTING TABLE" else "CRAFTING"
  out := label v out (left+(if gridWidth == 3 then 26 else 105)) 16 heading 0.84 0.24
  for i in [:45] do
    if i ≥ 36 && !Workbench.cellOnGrid gridWidth (i-36) then continue
    let (x,y) := origin gridWidth left i
    let stack := if i < 36 then w.slots[i]! else w.cells[i-36]?.getD {}
    out := slot v out x y stack (i == w.hotbar || i == 36+w.cursor)
  let result := ((Workbench.preview s).map (·.output)).getD {}
  let (x,y) := origin gridWidth left 45
  out := rect v out (x-16) (y+8) 10 3 (swatch 18)
  for dx in [:5] do
    out := rect v out (x-7+dx.toFloat) (y+5+dx.toFloat) 1 (9-2*dx.toFloat) (swatch 18)
  out := slot v out x y result false
  if !w.overflow.isEmpty then
    let (rx,ry) := origin gridWidth left 46
    out := label v out (left+74) (ry+5) "CLAIM OLD STOCK >" 0.74 0.24
    out := slot v out rx ry w.overflow[0]! false
  out := label v out (left+(if gridWidth == 2 then 35 else 13)) 89 "INVENTORY" 0.81 0.24
  return out

private def slotAt (width x y : Float) (count : Nat)
    (pos : Float → Nat → Float × Float) (extent : Float := 19) : Option Nat := (List.range count).find? fun i =>
  let (sx,sy) := pos ((width-206)/2) i
  x >= sx && y >= sy && x < sx+extent && y < sy+extent

private def hit (s : Session) (width x y : Float) : Option Nat := do
  let i ← slotAt width x y (if Workbench.gridWidth s == 2 then 51 else 47) (origin (Workbench.gridWidth s))
  if 36 ≤ i && i < 45 && !Workbench.cellOnGrid (Workbench.gridWidth s) (i-36) then none else some i

private def hoverCell (s : Session) (width x y : Float) : Option ((Float × Float) × Stack) := do
  let left := (width-206)/2
  let pack := Workbench.layout s
  if let some (window,contents) := openStorage s then
    let i ← slotAt width x y (36+contents.size) (storageOrigin window) (if s.dispenserOpen then 20 else 19)
    let stack ← if i < 36 then pack.slots[i]? else contents[i-36]?
    return (storageOrigin window left i, stack)
  if let some p := s.openFurnace then
    let i ← slotAt width x y 39 furnaceCellOrigin
    let stack ← if i < 36 then pack.slots[i]? else (Furnaces.get s.furnaces p).cells[i-36]?
    return (furnaceCellOrigin left i, stack)
  let i ← hit s width x y
  let stack ← if i < 36 then pack.slots[i]? else if i < 45 then pack.cells[i-36]?
    else if i == 45 then some (((Workbench.preview s).map (·.output)).getD {})
    else if i ≥ 47 then some (s.armour[i-47]?.getD {}) else pack.overflow[0]?
  return (origin (Workbench.gridWidth s) left i, stack)

def hovered (s : Session) (width x y : Float) : Option Stack :=
  (hoverCell s width x y).map Prod.snd

def drawHeld (s : Session) (width x y : Float) : ByteArray := Id.run do
  let v : Canvas := ⟨width,240⟩
  let held := s.crafting.held
  let cell := hoverCell s width x y
  let out := match cell with
    | some ((sx,sy),_) => rect v ByteArray.empty (sx+1) (sy+1) 17 17 slotHighlightUV
    | none => ByteArray.empty
  if held.count > 0 then
    return countLabel v (stackIcon v out x (y-7) held) (x+8) (y+5) held
  let some (_,item) := cell | return out
  if item.count == 0 then return out
  let d := Slots.durability item.name
  let name := itemName item
  let uses := if d > 0 then s!"{d-item.wear}/{d} uses" else ""
  let w := 8+max (6*0.84*name.length.toFloat) (6*0.72*uses.length.toFloat)
  let h : Float := if d > 0 then 26 else 15
  let left := if x+9+w < width then x+9 else max 1 (x-w-9)
  let top := max 1 (min (v.h-h-1) (y-10))
  let panel := rect v out left top w h (swatch 5)
  let panel := label v panel (left+4) (top+3) name 0.84
  return if d > 0 then label v panel (left+4) (top+15) uses 0.72 else panel

def hotbarKey (s : Session) (width x y : Float) (slot : Nat) : Session := Id.run do
  if slot ≥ 9 || s.health == 0 || s.dispenserOpen || s.openFurnace.isSome then return s
  let left := (width-206)/2
  let inventoryOrigin := if let some (view,_) := openStorage s then storageOrigin view
    else origin (Workbench.gridWidth s)
  let w := Workbench.layout s
  for i in [:36] do
    let (sx,sy) := inventoryOrigin left i
    if x >= sx && y >= sy && x < sx+19 && y < sy+19 then
      let changed := (w.slots.set! i w.slots[slot]!).set! slot w.slots[i]!
      return Workbench.selectHotbar (Workbench.replaceSlots s changed w.held) slot
  return Workbench.selectHotbar s slot

private def containerPointer (s : Session) (width x y : Float) (kind : Nat) (source : Option Nat)
    (shift : Bool) (count : Nat) (position : Float → Nat → Float × Float)
    (act : Bool → Nat → Bool → Bool → Session) : Session × Option Nat := Id.run do
  let target := slotAt width x y count position (if s.dispenserOpen then 20 else 19)
  let some i := target | return (s,none)
  let container := i ≥ 36
  let index := if container then i-36 else i
  if kind == 1 || kind == 2 then
    return (act container index (kind == 2) shift, if shift then none else some i)
  if (kind == 3 || kind == 4) && source.isSome && source != target && s.crafting.held.count > 0 then
    return (act container index (kind == 4) false,none)
  return (s,none)

private def outsidePanel (s : Session) (width x y : Float) : Bool :=
  let station := s.openCart.isSome || s.openChest.isSome || s.openFurnace.isSome
  let left := (width-206)/2
  if s.dispenserOpen then
    x < dispenserLeft left || x ≥ width-dispenserLeft left || y < dispenserTop || y ≥ 240-dispenserTop
  else
  let large := s.openChest.any fun p => (s.chestView p).large
  let top : Float := if large then 1 else if station then 12 else 9
  let bottom : Float := if large then 237 else if station then 202 else if (Workbench.layout s).overflow.isEmpty then 193 else 212
  x < left || x ≥ left+206 || y < top || y ≥ bottom

def pointer (s : Session) (width x y : Float) (kind : Nat) (source : Option Nat) (shift : Bool := false) : Session × Option Nat :=
  if s.health == 0 || (kind > 2 && (s.dispenserOpen || s.openFurnace.isSome)) then (s,none) else
  if (kind == 1 || kind == 2) && outsidePanel s width x y then (Workbench.throwCursor s (kind == 2),none) else
  if let some i := s.openCart then
    containerPointer s width x y kind source shift 63 chestCellOrigin (ChestItems.cartAct s i) else
  if let some p := s.openChest then
    let window := s.chestView p
    containerPointer s width x y kind source shift (36+(window.read s.chests).size) (storageOrigin window) (ChestItems.act s p) else
  if let some p := s.openFurnace then containerPointer s width x y kind source shift 39 furnaceCellOrigin (FurnaceItems.act s p) else
  let target := hit s width x y
  if kind == 1 || kind == 2 then
    match target with
    | none => (s,none)
    | some 45 => (Workbench.collect s (!shift) shift, if shift then none else target)
    | some 46 => (if kind == 1 then Workbench.claimOverflow s else s,target)
    | some i => if i ≥ 47 then (Workbench.clickArmour s (i-47) (kind == 2) shift,target) else if shift then
        (if i < 36 then (if Workbench.gridWidth s == 2 then Workbench.quickEquip s i else Workbench.quickMove s i) else Workbench.quickGrid s (i-36),none)
      else (Workbench.clickCell s i (kind == 2),target)
  else if kind == 3 || kind == 4 then
    if source.isSome && source != target && s.crafting.held.count > 0 then
      if let some i := target then
        if i < 45 then (Workbench.clickCell s i (kind == 4),none)
        else if i ≥ 47 then (Workbench.clickArmour s (i-47) (kind == 4) false,none) else (s,none)
      else (s,none)
    else (s,none)
  else (s,source)

end Voxel.WorkbenchHUD
