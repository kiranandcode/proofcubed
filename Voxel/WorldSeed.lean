namespace Voxel.WorldSeed

def forMenu (text : String) (fallback : Option Nat) : Option Nat :=
  if text.isEmpty then fallback else
    some ((text.toInt?.map (·.toInt64.toUInt64.toNat)).getD (hash text).toNat)

end Voxel.WorldSeed
