import Voxel.Flow

namespace Voxel.Lava

def metadata : Block → Option Nat
  | .lava => some 0
  | .lavaFlow n falling => some (n.val + if falling then 8 else 0)
  | _ => none

private def fromMeta (n : Nat) : Block :=
  if n == 0 then .lava else .lavaFlow ⟨n%8,Nat.mod_lt _ (by decide)⟩ (n ≥ 8)

private def feeds (p : Pos) : List Pos :=
  Flow.above p :: Flow.sides p

def cooled (w : World) (p : Pos) (b : Block) : Block :=
  if !b.isLava || !(feeds p).any (fun q => (w.get q).isWater) then b else
    match metadata b with
    | some 0 => .obsidian
    | some n => if n ≤ 4 then .cobble else b
    | none => b

theorem cooling_with_water_above (b : Block) (w : World) (p : Pos)
    (water : (w.get (Flow.above p)).isWater = true) :
    cooled w p b = match metadata b with
      | some 0 => .obsidian
      | some n => if n ≤ 4 then .cobble else b
      | none => b := by
  cases b <;> simp [cooled,feeds,water,Block.isLava,metadata]

private def canEnter (b : Block) : Bool := b.passable && !b.isLava

private def routeOpen (b : Block) : Bool := b.passable && !b.isLavaSource

private def routes (w : World) (p : Pos) : List Pos :=
  Flow.rankedExits routeOpen Block.passable w p

private def attenuation (nether : Bool) : Nat := if nether then 1 else 2

def incoming (w : World) (p : Pos) (nether : Bool) : Option Nat := Id.run do
  if let some up := metadata (w.get (Flow.above p)) then return some (8+up%8)
  let levels := (Flow.sides p).filterMap fun q => (metadata (w.get q)).map fun n => if n ≥ 8 then 0 else n
  let some low := levels.min? | return none
  let n := low + attenuation nether
  return if n < 8 then some n else none

def slowing (old : Nat) (supply : Option Nat) : Bool :=
  old > 0 && old < 8 && supply.any (fun n => old < n && n < 8)

def needsDraw (w : World) (p : Pos) (nether : Bool) : Bool :=
  (metadata (w.get p)).any fun old => slowing old (incoming w p nether)

def sourceEdits (w : World) (p : Pos) (nether : Bool) (decayDraw : Nat) : List (Pos × Block) := Id.run do
  let some old := metadata (w.get p) | return []
  let proposed := if old == 0 then some 0 else incoming w p nether
  let level := if slowing old proposed && decayDraw % 4 != 0 then some old else proposed
  let center := level.map fromMeta |>.getD .air
  let mut changes := if center == w.get p then [] else [(p,center)]
  let w := if changes.isEmpty then w else w.set p center
  let down := Flow.below p
  if canEnter (w.get down) then
    let dropping := fromMeta (level.map (fun n => 8+n%8) |>.getD 7)
    return changes ++ [(down,cooled w down dropping)]
  let some n := level | return changes
  if n != 0 && (w.get down).passable then return changes
  let step := if n ≥ 8 then 1 else n+attenuation nether
  if step ≥ 8 then return changes
  for q in routes w p do
    if canEnter (w.get q) then changes := changes ++ [(q,cooled w q (fromMeta step))]
  return changes

def next (w : World) (p : Pos) (nether := false) : Block := Id.run do
  let old := w.get p
  let after := cooled w p old
  if after != old then return after
  if old.isLava then return ((sourceEdits w p nether 0).lookup p).getD old
  for q in feeds p do
    if let some b := (sourceEdits w q nether 0).lookup p then return b
  return old

theorem water_cools_source (w : World) (p : Pos) (source : w.get p = .lava)
    (water : (w.get (Flow.above p)).isWater = true) : next w p = .obsidian := by
  simp [next,cooled,feeds,source,water,Block.isLava,metadata]

theorem falling_keeps_level (n : Fin 8) : metadata (fromMeta (8+n.val)) = some (8+n.val) := by
  have h := n.isLt
  simp [fromMeta,metadata,Nat.mod_eq_of_lt h,Nat.add_comm]

end Voxel.Lava
