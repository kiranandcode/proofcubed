import Lean
import Voxel.JavaRandom

namespace Voxel.FurnaceCart
open Lean

structure Engine where
  fuel : Int32 := 0
  pushX : Float := 0
  pushZ : Float := 0
  rng : JavaRandom.RNG := JavaRandom.seed 0
  deriving Inhabited, BEq

instance : ToJson Engine := ⟨fun e => Json.mkObj [
  ("fuel",toJson e.fuel.toInt16.toInt),("pushX",toJson e.pushX.toBits),
  ("pushZ",toJson e.pushZ.toBits),("rng",toJson e.rng)]⟩

instance : FromJson Engine where
  fromJson? j := do
    let fuel ← j.getObjValAs? Int "fuel"
    let rng ← j.getObjValAs? Nat "rng"
    let x := Float.ofBits (← j.getObjValAs? UInt64 "pushX")
    let z := Float.ofBits (← j.getObjValAs? UInt64 "pushZ")
    unless fuel ≥ -32768 && fuel ≤ 32767 && rng < 2^48 && x.isFinite && z.isFinite &&
        (x*x+z*z).isFinite do throw "Invalid furnace minecart"
    return ⟨fuel.toInt32,x,z,rng⟩

structure Exhaust where
  x : Float
  y : Float
  z : Float
  salt : Nat
  deriving Inhabited, BEq, Repr

def burned (before after : Option Engine) : Bool :=
  match before, after with
  | some a, some b => b.fuel == a.fuel-1 && b.rng == (JavaRandom.bounded 4 a.rng).2
  | _, _ => false

def interact (e : Engine) (coal : Bool) (dx dz : Float) : Engine :=
  {e with fuel := if coal then e.fuel+1200 else e.fuel, pushX := dx, pushZ := dz}

theorem fuel_after_coal (e : Engine) (x z : Float) :
    (interact e true x z).fuel = e.fuel+1200 := rfl

theorem fuel_after_other (e : Engine) (x z : Float) :
    (interact e false x z).fuel = e.fuel := rfl

def consume (e : Engine) (thrust : Bool) : Engine := Id.run do
  if !thrust then return e
  let (roll,rng) := JavaRandom.bounded 4 e.rng
  if roll != 0 then return {e with rng}
  let fuel := e.fuel-1
  return if fuel < 0 then {e with rng,fuel,pushX := 0,pushZ := 0} else {e with rng,fuel}

theorem idle_preserves_engine (e : Engine) : consume e false = e := rfl

end Voxel.FurnaceCart
