import Voxel.JavaRandom
namespace Voxel.Arbor
inductive Species where
  | oak | spruce | birch
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited, Hashable
end Voxel.Arbor
