import Voxel.Session

namespace Voxel.TerrainCodec
open Lean

structure Run where
  first : Nat
  count : Nat
  block : Block
  deriving Inhabited

private def runs (chunk : Chunk) : Except String (Array Run) := do
  let ordered ← if chunk.size ≤ 512 then
      pure (chunk.toArray.qsort (fun a b => a.1 < b.1))
    else do

      let mut a := Array.emptyWithCapacity chunk.size
      for i in [:4096] do
        if let some b := chunk[(i : Int)]? then a := a.push ((i : Int), b)
      if a.size != chunk.size then throw "World contains an invalid chunk offset"
      pure a
  let mut result := #[]
  let mut current : Option Run := none
  for (offset,b) in ordered do
    if offset < 0 || offset ≥ 4096 then throw "World contains an invalid chunk offset"
    let i := offset.toNat
    if let some run := current then
      if run.block == b && run.first+run.count == i then
        current := some {run with count := run.count+1}
        continue
      result := result.push run
    current := some ⟨i,1,b⟩
  if let some run := current then result := result.push run
  return result

def encode (world : World) : Except String Json := do
  let chunks := world.chunks.toArray.qsort fun (k,_) (l,_) =>
    k.1 < l.1 || (k.1 == l.1 && (k.2.1 < l.2.1 || (k.2.1 == l.2.1 && k.2.2 < l.2.2)))
  let mut records := #[]
  for (k,chunk) in chunks do
    if chunk.isEmpty then continue
    let rs ← runs chunk
    let packed := rs.map fun r => Json.arr #[toJson r.first, toJson r.count, toJson r.block]
    records := records.push (.arr #[toJson k.1,toJson k.2.1,toJson k.2.2,.arr packed])
  return .arr records

private def fixed (j : Json) (n : Nat) (kind : String) : Except String (Array Json) := do
  let a ← j.getArr?
  if a.size != n then throw ("Invalid " ++ kind ++ " record")
  return a

def decode (j : Json) : Except String (Array (Pos × Block)) := do
  let mut edits := #[]
  let mut seen : Std.HashSet ChunkKey := ∅
  for entry in ← j.getArr? do
    let a ← fixed entry 4 "chunk"
    let k : ChunkKey := (← a[0]!.getInt?, ← a[1]!.getInt?, ← a[2]!.getInt?)
    if seen.contains k then throw "Duplicate terrain chunk"
    seen := seen.insert k
    let rs ← a[3]!.getArr?
    if rs.isEmpty then throw "Empty terrain chunk"
    let mut stop := 0
    for run in rs do
      let row ← fixed run 3 "run"
      let first ← row[0]!.getNat?
      let count ← row[1]!.getNat?
      let b : Block ← fromJson? row[2]!
      if count == 0 || first < stop || first+count > 4096 then throw "Invalid terrain run interval"
      stop := first+count
      for n in [first:stop] do edits := edits.push (unpack k n, b)
  return edits

theorem unpack_chunk_offset (k : ChunkKey) (i : Nat) (h : i < 4096) :
    (unpack k i).chunk = k ∧ (unpack k i).offset = i := by
  rcases k with ⟨x,y,z⟩
  simp only [unpack, Pos.chunk, Pos.offset, Prod.mk.injEq]
  constructor
  · exact ⟨by omega, by omega, by omega⟩
  · omega

end Voxel.TerrainCodec
