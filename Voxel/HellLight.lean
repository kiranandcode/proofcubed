import Voxel.World
import Lean.Data.Json.FromToJson.Basic

namespace Voxel.HellLight
open Lean

abbrev Columns := Std.HashMap (Int × Int) ByteArray
structure Field where
  columns : Columns := ∅
  deriving Inhabited

private def emptyColumn : ByteArray := ⟨Array.replicate 128 0⟩

def level (s : Field) (p : Pos) : Nat :=
  if p.y < 0 || p.y ≥ 128 then 0 else
    ((s.columns[(p.x,p.z)]?.bind (·[p.y.toNat]?)).getD 0).toNat

private def put (s : Field) (p : Pos) (n : Nat) : Field :=
  let k := (p.x,p.z)
  let col := s.columns[k]?.getD emptyColumn
  ⟨s.columns.insert k (col.set! p.y.toNat n.toUInt8)⟩

private def adjacent (p : Pos) : List Pos := [
  {p with x := p.x-1},{p with x := p.x+1},{p with y := p.y-1},
  {p with y := p.y+1},{p with z := p.z-1},{p with z := p.z+1}]

private def emission (b : Block) : Nat :=
  if b.isLava || b == .fire || b == .glowstone then 15 else if b == .flora .brownMushroom then 1 else 0

private def resident (loaded : Std.HashSet (Int × Int)) (p : Pos) : Bool :=
  p.y ≥ 0 && p.y < 128 && ([p.x-1,p.x+1] : List Int).all fun x =>
    ([p.z-1,p.z+1] : List Int).all fun z => loaded.contains (x/16,z/16)

private partial def drain (w : World) (loaded : Std.HashSet (Int × Int)) (s : Field)
    (queue : List Pos) : Field := Id.run do
  let p :: rest := queue | return s
  if !resident loaded p then return drain w loaded s rest
  let b := w.get p
  let source := emission b
  let ns := adjacent p
  let n := if b.passable || b.seeThrough then
      max source ((ns.foldl (fun best q => max best (level s q)) 0) - (if b.isWater then 3 else 1))
    else source
  if level s p == n then return drain w loaded s rest
  let s := put s p n
  let todo := ns.filter fun q => level s q != max (n-1) (emission (w.get q))
  return drain w loaded s (todo ++ rest)

def changedCells (before after : World) : List Pos := Id.run do
  let mut todo := []
  let keys := (before.chunks.fold (fun acc k _ => acc.insert k) (∅ : Std.HashSet ChunkKey))
  let keys := after.chunks.fold (fun acc k _ => acc.insert k) keys
  for k in keys do
    let old := before.chunks[k]?.getD ∅
    let next := after.chunks[k]?.getD ∅
    if old == next then continue
    for (i,b) in next do
      if old[i]? != some b then todo := unpack k i :: todo
    for (i,_) in old do
      if !next.contains i then todo := unpack k i :: todo

  for k in before.betaStill do
    if !after.betaStill.contains k then todo := ⟨k.1,k.2.1,k.2.2⟩ :: todo
  for k in after.betaStill do
    if !before.betaStill.contains k then todo := ⟨k.1,k.2.1,k.2.2⟩ :: todo
  return todo

def flush (before after : World) (loaded : Std.HashSet (Int × Int)) (s : Field) : Field :=
  drain after loaded s (changedCells before after)

instance : ToJson Field where
  toJson s := Id.run do
    let mut rows : Array (Int × Int × Array Nat) := #[]
    for ((x,z),col) in s.columns do
      let mut runs := #[]
      let mut y := 0
      while y < 128 do
        let value := col[y]!
        let start := y
        y := y+1
        while y < 128 && col[y]! == value do y := y+1
        if value != 0 then runs := runs.push ((start*128+(y-start-1))*16+value.toNat)
      if !runs.isEmpty then rows := rows.push (x,z,runs)
    return toJson rows

instance : FromJson Field where
  fromJson? j := do
    let rows : Array (Int × Int × Array Nat) ← fromJson? j
    let mut cols : Columns := ∅
    for (x,z,runs) in rows do
      if cols.contains (x,z) then throw "Duplicate Hell light column"
      let mut col := emptyColumn
      let mut stop := 0
      for r in runs do
        let start := r/2048
        let count := r/16%128+1
        if start < stop || start+count > 128 || r%16 == 0 then throw "Invalid Hell light run"
        stop := start+count
        for y in [start:stop] do col := col.set! y (r%16).toUInt8
      cols := cols.insert (x,z) col
    return ⟨cols⟩

end Voxel.HellLight
