import Std

namespace Voxel.JavaRandom

abbrev RNG := Nat

def seed (n : Nat) : RNG := (n ^^^ 0x5deece66d) % 2^48

def step (s : RNG) : RNG := (s * 0x5deece66d + 11) % 2^48

def bits (n : Nat) : StateM RNG Nat := fun s =>
  let next := step s
  (next / 2^(48-n), next)

def bounded (bound : Nat) : StateM RNG Nat := fun state =>
  if bound == 0 || bound ≥ 2^31 then (0,state)
  else if bound &&& (bound-1) == 0 then
    let (word,next) := bits 31 state
    (bound*word/2^31,next)
  else
    let lim := 2^31 - 2^31%bound
    let rec draw (s : RNG) : Nat → Nat × RNG
      | 0 => (0,s)
      | n+1 =>
        let (word,next) := bits 31 s
        if word < lim then (word%bound,next) else draw next n
    draw state ((2^31%bound)*2^17+1)

theorem step_range (s : RNG) : step s < 2^48 := Nat.mod_lt _ (by decide)

end Voxel.JavaRandom

namespace Voxel.JavaRandom

def nextLong : StateM RNG Int := do
  let signed := fun (word : Nat) => if word < 2^31 then (word:Int) else (word:Int)-2^32
  let hi := signed (← bits 32)
  let lo := signed (← bits 32)
  let word := (hi*2^32+lo)%2^64
  return if word < 2^63 then word else word-2^64

def populationSeed (worldSeed : Nat) (cx cz : Int) : Nat :=
  let (a,first) := nextLong (seed worldSeed)
  let (b,_) := nextLong first
  let ax := a.tdiv 2*2+1
  let az := b.tdiv 2*2+1
  seed ((((cx*ax+cz*az)%2^64).toNat) ^^^ worldSeed)

end Voxel.JavaRandom
