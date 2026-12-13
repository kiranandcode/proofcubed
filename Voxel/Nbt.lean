import Std
namespace Voxel.Nbt

inductive Tag where
  | number (value : Int)
  | floatBits (value : UInt32)
  | realBits (value : UInt64)
  | ints (value : Array UInt32)
  | bytes (value : ByteArray)
  | string (value : String)
  | children (value : Array Tag)
  | compound (value : Array (String × Tag))
  | longs (value : Array UInt64)
  deriving Inhabited

def Tag.field (v : Tag) (name : String) : Option Tag := do
  let .compound fields := v | none
  return (← fields.find? (fun f => f.1 == name)).2

def Tag.int? : Tag → Option Int | .number n => some n | _ => none
def Tag.str? : Tag → Option String | .string s => some s | _ => none
def Tag.array? : Tag → Option (Array Tag) | .children a => some a | _ => none

private abbrev Parser := StateT Nat (Except String)
private def readN (data : ByteArray) (n : Nat) : Parser Nat := do
  let pos ← get
  if pos + n > data.size then throw "Truncated NBT"
  let mut v := 0
  for i in [pos:pos+n] do v := v*256 + data[i]!.toNat
  set (pos+n)
  return v

private def raw (data : ByteArray) (n : Nat) : Parser ByteArray := do
  let pos ← get
  if pos + n > data.size then throw "Truncated NBT array"
  set (pos+n)
  return data.extract pos (pos+n)

private def readStr (data : ByteArray) : Parser String := do
  let n ← readN data 2
  let a ← raw data n

  return (String.fromUTF8? a).getD ""

private def signed (n bits : Nat) : Int :=
  if n < 2^(bits-1) then Int.ofNat n else (n : Int) - (2^bits : Nat)

private partial def payload (data : ByteArray) (kind depth : Nat) : Parser Tag := do
  if depth > 64 then throw "NBT nesting exceeds 64"
  match kind with
  | 5 => return .floatBits (← readN data 4).toUInt32
  | 6 => return .realBits (← readN data 8).toUInt64
  | 1 | 2 | 3 | 4 =>
    let n := match kind with | 1 => 1 | 2 => 2 | 3 | 5 => 4 | _ => 8
    return .number (signed (← readN data n) (n*8))
  | 7 => return .bytes (← raw data (← readN data 4))
  | 8 => return .string (← readStr data)
  | 9 =>
    let subtype ← readN data 1
    let count := (signed (← readN data 4) 32).toNat
    if count > data.size - (← get) || count > 1048576 then throw "Invalid NBT list length"
    let mut values := #[]
    for _ in [:count] do values := values.push (← payload data subtype (depth+1))
    return .children values
  | 10 =>
    let mut fields := #[]
    repeat
      let subtype ← readN data 1
      if subtype == 0 then break
      let name ← readStr data
      fields := fields.push (name, ← payload data subtype (depth+1))
    return .compound fields
  | 11 | 12 =>
    let count ← readN data 4
    let width := if kind == 12 then 8 else 4
    if count*width > data.size - (← get) then throw "Invalid NBT number array length"
    if kind == 11 then
      let mut arr := #[]
      for _ in [:count] do arr := arr.push (← readN data 4).toUInt32
      return .ints arr
    let mut arr := #[]
    for _ in [:count] do arr := arr.push (← readN data width).toUInt64
    return .longs arr
  | _ => throw "Unsupported NBT tag"

def parse (data : ByteArray) : Except String Tag := do
  let parser : Parser Tag := do
    if (← readN data 1) != 10 then throw "Expected NBT compound root"
    let _ ← readStr data
    payload data 10 0
  let (v, n) ← parser.run 0
  if n != data.size then throw "Trailing NBT bytes"
  return v

@[extern "voxel_inflate"] opaque inflate (bytes : @& ByteArray) : IO ByteArray
end Voxel.Nbt
