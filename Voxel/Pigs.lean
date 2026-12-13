import Voxel.Grazers
import Voxel.Daylight

namespace Voxel.Pigs
open Lean Physics

def raw := "mobs:pork_raw"
def cooked := "mobs:pork_cooked"
abbrev radius := Grazers.radius
def height : Int := 900
abbrev Pig := Grazers.Animal

structure State where
  pig : Option Pig := none
  waitTicks : Nat := 60
  serial : Nat := 0
  deriving Repr, BEq, Inhabited, ToJson, FromJson

def State.herd (s : State) : Grazers.State := ⟨s.pig,s.waitTicks,s.serial⟩
def fromHerd (s : Grazers.State) : State := ⟨s.animal,s.waitTicks,s.serial⟩
abbrev clear := Grazers.clear height
abbrev overlapsCell := Grazers.overlapsCell height
abbrev touches := Grazers.touches height
abbrev hit := Grazers.hit height
abbrev slide := Grazers.slide height
abbrev slide_clear := Grazers.slide_clear height
abbrev advance := Grazers.advance height

def spawn (w : World) (time : Nat) (player : Body) (serial : Nat) : Option Pig := do
  guard (!w.generator.isNether)
  guard (Daylight.ratio (Daylight.luantiTime time) ≥ 600)
  let offsets : Array (Int × Int) := #[(0,8),(6,6),(-8,0),(-6,-6),(0,-8),(6,-6),(8,0),(-6,6)]
  let (dx,dz) := offsets[serial%8]!
  let p := player.cell
  ([0,1,-1,2,-2,3,-3,4,-4] : List Int).findSome? fun dy =>
    let cell : Pos := ⟨p.x+dx,p.y+dy,p.z+dz⟩
    let b := Physics.spawn cell
    let exposed := (List.range 8).all fun i => (w.get {cell with y := cell.y+i}).passable
    if w.get {cell with y := cell.y-1} == .grass && w.get cell == .air && exposed && clear w b then
      let n := Grazers.randomWord (time+13*serial+17*cell.x.natAbs+31*cell.z.natAbs)
      some {body := b, yaw := (n%8)*45, yieldCount := ⟨(n/257)%3, Nat.mod_lt _ (by decide)⟩}
    else none

def encounter (w : World) (time : Nat) (oldPlayer player : Body) (s : State) (light : Pos → Nat := fun _ => 15) : Body × State :=
  let r := Grazers.encounter height spawn w time oldPlayer player s.herd light
  (r.1,fromHerd r.2)

theorem encounter_player_clear (w : World) (t : Nat) (old pa : Body) (s : State) (valid : canOccupy w pa = true) (light : Pos → Nat := fun _ => 15) :
    canOccupy w (encounter w t old pa s light).1 = true := Grazers.encounter_player_clear _ _ _ _ _ _ _ valid light

structure Strike where
  state : State
  landed : Bool := false
  meat : Nat := 0
  deriving Inhabited

def punch (w : World) (a : Body) (yaw pitch : Int) (damage : Nat) (s : State) : Strike :=
  let r := Grazers.punch height w a yaw pitch damage s.herd
  ⟨fromHerd r.state,r.landed,r.yield⟩

theorem punch_yield (w : World) (a : Body) (yaw pitch : Int) (d : Nat) (s : State) :
    (punch w a yaw pitch d s).meat ≤ 2 ∧
    ((punch w a yaw pitch d s).meat > 0 → (punch w a yaw pitch d s).state.pig = none) :=
  Grazers.punch_yield _ _ _ _ _ _ _

end Voxel.Pigs
