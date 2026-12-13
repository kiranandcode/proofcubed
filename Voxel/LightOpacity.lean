import Voxel.World

namespace Voxel

def Block.lightOpacity : Block → Nat
  | .fire | .air | .skeletonSpawner | .zombieSpawner | .spiderSpawner => 0
  | .leaves | .spruceLeaves | .birchLeaves => 1
  | .flora f => if f.crossed || f == .cactus then 0 else 15
  | .glass | .snowLayer _ => 0
  | .water | .flowing .. | .ice => 3
  | _ => 15

end Voxel
