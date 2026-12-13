import Std

namespace Voxel.NetherTerrain

inductive Material where
  | air | bedrock | netherrack | lava | glowstone | soulSand
  deriving BEq, DecidableEq, Repr, Inhabited

private def lattice (seed : Nat) (x z : Int) : Int :=
  let h := (x.toInt64.toUInt64 * 341873128712 + z.toInt64.toUInt64 * 132897987541 + seed.toUInt64)
  let a := (h ^^^ (h >>> 27)) * 0x94d049bb133111eb
  Int.ofNat ((a ^^^ (a >>> 31)).toNat % 256)

private def noise (seed : Nat) (x z span : Int) : Int :=
  let u := x % span
  let v := z % span
  let a := x / span
  let b := z / span
  let row := fun j => (span-u)*lattice seed a j + u*lattice seed (a+1) j
  ((span-v)*row b + v*row (b+1)) / (span*span)

def lavaLevel : Int := 31

private def floorHeight (seed : Nat) (x z : Int) : Int :=
  15 + noise seed x z 36 / 9 + noise (seed+7) x z 12 / 24

def spawnY (seed : Nat) (x z : Int) : Int :=
  max lavaLevel (floorHeight seed x z) + 1

structure Column where
  floor : Int
  ceiling : Int
  pillar : Int

def column (seed : Nat) (x z : Int) : Column :=
  ⟨floorHeight seed x z, 61 + noise (seed+13) x z 28 / 9, noise (seed+31) x z 15⟩

def Column.sample (c : Column) (y : Int) : Material :=
    if y ≤ 0 || y ≥ 127 then .bedrock
    else if y < 12 || y > 99 then .netherrack
    else if y ≤ c.floor then .netherrack
    else if y ≤ lavaLevel then .lava
    else if y ≥ c.ceiling || c.pillar > 212 + min 15 ((y-53).natAbs : Int) then .netherrack
    else .air

instance : CoeFun Column (fun _ => Int → Material) := ⟨Column.sample⟩

def cell (seed : Nat) (x y z : Int) : Material := column seed x z y

structure Deposits where
  rock : Column
  sandDepth : Int
  glowDepth : Int

def deposits (seed : Nat) (x z : Int) : Deposits :=
  let rock := column seed x z
  let sand := noise (seed+47) x z 11
  let sandDepth := if rock.floor ≥ lavaLevel-3 && rock.floor ≤ lavaLevel+6 && sand > 133
    then 1+(sand-133)/42 else 0
  let glow := noise (seed+89) x z 8
  let glowDepth := if glow > 181 && rock.pillar < 212
    then 1+(glow-181)/20+lattice (seed+90) x z % 3 else 0
  ⟨rock,sandDepth,glowDepth⟩

def Deposits.sample (c : Deposits) (y : Int) : Material :=
  match c.rock y with
  | .netherrack => if y ≤ c.rock.floor && c.rock.floor-c.sandDepth < y then .soulSand else .netherrack
  | .air => if c.rock.ceiling-c.glowDepth ≤ y then .glowstone else .air
  | other => other

theorem deposits_preserve_bedrock (c : Deposits) (y : Int) (rock : c.rock y = .bedrock) :
    c.sample y = .bedrock := by simp [Deposits.sample,rock]

theorem deposits_preserve_lava (c : Deposits) (y : Int) (lava : c.rock y = .lava) :
    c.sample y = .lava := by simp [Deposits.sample,lava]

theorem sealed_floor (seed : Nat) (x z : Int) : cell seed x 0 z = .bedrock := by
  simp [cell,Column.sample]

theorem sealed_roof (seed : Nat) (x z : Int) : cell seed x 127 z = .bedrock := by
  simp [cell,Column.sample]

theorem landing_above_lava (seed : Nat) (x z : Int) : lavaLevel < spawnY seed x z := by
  unfold spawnY
  omega

end Voxel.NetherTerrain
