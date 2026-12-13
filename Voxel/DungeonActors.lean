import Voxel.Arrows
import Voxel.Creatures
import Voxel.Spider
import Voxel.Spawner

namespace Voxel.DungeonActors
open Lean

structure Cage where
  pos : Pos
  delay : Int := 20
  rng : Nat
  deriving Inhabited, BEq, ToJson, FromJson

def cage (p : Pos) (world : Generator) : Cage :=
  let seed := match world with | .legacy => 0 | .overworld n | .nether n | .netherDeposits n => n
  ⟨p,20,JavaRandom.seed (hash (p.x,p.y,p.z,seed)).toNat⟩

def restoreCages (existing : Array Cage) (edits : Array (Pos × Block)) (world : Generator) : Array Cage :=
  edits.foldl (init := existing) fun clocks (p,b) =>
    if b.isSpawner && !clocks.any (·.pos == p) then clocks.push (cage p world) else clocks

inductive Mob where
  | walker (mob : Creatures.Creature)
  | skeleton (mob : Arrows.Skeleton)
  | spider (mob : Spider.Mob)
  deriving Inhabited, BEq, ToJson, FromJson

structure Resident where
  id : Nat
  mob : Mob
  deriving Inhabited, BEq, ToJson, FromJson

def Mob.setBody (m : Mob) (b : Physics.Body) : Mob := match m with
  | .walker w => .walker {w with body := b}
  | .spider a => .spider {a with body := b}
  | .skeleton k => .skeleton {k with body := b}

def Mob.body : Mob → Physics.Body
  | .walker m => m.body | .skeleton m => m.body | .spider m => m.body

def Mob.kind : Mob → Block
  | .walker _ => .zombieSpawner | .skeleton _ => .skeletonSpawner | .spider _ => .spiderSpawner

def dimensions (kind : Block) : Int × Int :=
  if kind == .spiderSpawner then (Spider.radius,Spider.height) else (300,1800)

def Mob.fromSite (kind : Block) (site : Spawner.Site) (salt : Nat) : Mob :=
  let p := site.feet
  let body : Physics.Body := {x := p.x,y := p.y,z := p.z}
  match kind with
  | .spiderSpawner => .spider {body,yaw := site.yaw,dark := true,loot := (hash (salt,p.x,p.z)).toNat%3}
  | .skeletonSpawner => .skeleton {body,yaw := site.yaw}
  | _ => .walker {body,yaw := site.yaw,health := 20}

def Mob.overlapsCell (m : Mob) (p : Pos) : Bool :=
  let b := m.body
  let (r,h) := dimensions m.kind
  Spawner.intersects ⟨b.x,b.y,b.z⟩ r h ⟨1000*p.x,1000*p.y,1000*p.z⟩
    ⟨1000*(p.x+1),1000*(p.y+1),1000*(p.z+1)⟩

def Mob.hits (m : Mob) (w : World) (eye : Sight.Point) (yaw pitch : Int) : Option Rat :=
  let (r,h) := dimensions m.kind
  let b := m.body
  Sight.hitBox w eye yaw pitch 3000 (b.x-r,b.y,b.z-r) (b.x+r,b.y+h,b.z+r)

def Mob.valid : Mob → Bool
  | .walker m => m.health > 0 && m.health ≤ 20
  | .skeleton m => m.health > 0 && m.health ≤ 20
  | .spider m => Spider.valid m

end Voxel.DungeonActors
