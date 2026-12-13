import Std

namespace Voxel

structure Pos where
  x : Int
  y : Int
  z : Int
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited

end Voxel
