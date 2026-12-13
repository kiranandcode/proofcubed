import Voxel.Milestones

namespace Voxel.AchievementMap
open Milestones

structure Node where
  badge : Badge
  x : Int
  y : Int
  description : String
  itemTile : Option Nat
  challenge : Bool := false
  deriving Inhabited, BEq

def nodes : List Node := Id.run do
  let registry := Milestones.all
  let layout : List (String × Int × Int × String × Option Nat) := [
    ("inventory",0,0,"Open your pack with I.",some 59),
    ("wood",2,0,"Collect a log.",none),
    ("table",4,0,"Build a crafting table.",none),
    ("pick",4,2,"Assemble a wooden pick.",some 96),
    ("furnace",2,2,"Build a furnace at the table.",none),
    ("iron",0,2,"Fire iron ore in a furnace.",some 23),
    ("rail",-2,2,"Ride a cart one kilometre from its starting point.",none),
    ("fish",2,4,"Cook your catch in a furnace.",some 90),
    ("stonePick",6,2,"Give a pick a stone head.",some 97),
    ("hoe",4,-2,"Make a wooden hoe.",some 128),
    ("bread",2,-2,"Use harvested wheat to make a loaf.",some 41),
    ("sword",6,0,"Carve a wooden blade.",some 64),
    ("hunter",8,0,"Defeat a hostile creature.",some 28),
    ("cow",6,-2,"Collect a hide.",some 103)]
  return layout.filterMap fun (id,x,y,desc,tile) => do
    let b ← registry.find? (·.id == id)
    return ⟨b,x,y,desc,tile,id == "rail"⟩

def available (earned : List String) (n : Node) := n.badge.parent.all earned.contains

def tooltip (earned : List String) (n : Node) : String :=
  if available earned n then n.description else
    let parent := nodes.find? fun p => some p.badge.id == n.badge.parent
    "Requires '" ++ (parent.map (·.badge.title)).getD "" ++ "'"

structure Scroll where
  x : Int := -82
  y : Int := -70
  deriving BEq, Inhabited, Repr

def bound (p : Scroll) : Scroll := ⟨max (-136) (min 114 p.x), max (-232) (min 66 p.y)⟩

theorem bound_range (p : Scroll) :
    -136 ≤ (bound p).x ∧ (bound p).x ≤ 114 ∧ -232 ≤ (bound p).y ∧ (bound p).y ≤ 66 := by
  simp [bound] <;> omega

structure Camera where
  x : Float := -82
  y : Float := -70
  deriving Inhabited

structure Drag where
  current : Camera := {}
  previous : Camera := {}
  target : Camera := {}
  last : Option (Int × Int) := none
  deriving Inhabited

private def Camera.toward (a b : Camera) (t : Float) : Camera :=
  ⟨a.x+(b.x-a.x)*t,a.y+(b.y-a.y)*t⟩

def Drag.scroll (d : Drag) (fraction : Float := 1) : Scroll :=
  let p := d.previous.toward d.current fraction
  bound ⟨p.x.floor.toInt64.toInt,p.y.floor.toInt64.toInt⟩

def tick (d : Drag) : Drag :=
  let dx := d.target.x-d.current.x
  let dy := d.target.y-d.current.y
  let next := if dx*dx+dy*dy < 4 then d.target else d.current.toward d.target 0.85
  {d with previous := d.current, current := next}

def move (d : Drag) (held : Bool) (x y : Int) : Drag := Id.run do
  if !held then return {d with last := none}
  let mut d := d
  if 8 ≤ x && x < 232 && 17 ≤ y && y < 172 then
    if let some (a,b) := d.last then
      let p := ⟨d.current.x+(a-x).toInt64.toFloat,d.current.y+(b-y).toInt64.toFloat⟩
      d := {d with current := p, previous := p, target := p}
    d := {d with last := some (x,y)}
  let t := d.target
  return {d with target := ⟨(if t.x ≥ 115 then 114 else max (-136) t.x),(if t.y ≥ 67 then 66 else max (-232) t.y)⟩}

def position (p : Scroll) (n : Node) : Int × Int := (16+24*n.x-p.x,17+24*n.y-p.y)

def visible (p : Scroll) (n : Node) : Bool :=
  let (x,y) := position p n
  decide (-24 ≤ x-16 ∧ x-16 ≤ 224 ∧ -24 ≤ y-17 ∧ y-17 ≤ 155)

def hover (p : Scroll) (x y : Int) : Option Node :=
  if x < 16 || x ≥ 240 || y < 17 || y ≥ 172 then none else
  nodes.find? fun n =>
    let (a,b) := position p n
    a ≤ x && x ≤ a+22 && b ≤ y && y ≤ b+22

def terrainTile (column depth : Nat) : Nat :=
  let band := (depth + column / 9) / 5
  if band % 5 == 0 then 18 else if band % 5 == 1 then 2 else 1

structure TerrainCell where
  x : Int
  y : Int
  depth : Nat
  tile : Nat

def terrainCells (p : Scroll) : Array TerrainCell := Id.run do
  let sx := (p.x+288).toNat
  let sy := (p.y+288).toNat
  let mut cells := #[]
  for j in [:((155+sy%16+15)/16)] do
    let depth := sy/16+j
    for i in [:((224+sx%16+15)/16)] do
      cells := cells.push ⟨16+Int.ofNat (16*i)-Int.ofNat (sx%16),
        17+Int.ofNat (16*j)-Int.ofNat (sy%16),depth,terrainTile (sx/16+i) depth⟩
  return cells

end Voxel.AchievementMap
