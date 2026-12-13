import Voxel.FurnaceCart
import Voxel.Slots
import Voxel.VehicleDamage
import Voxel.Physics

namespace Voxel
open Lean
deriving instance ToJson, FromJson for Pos

namespace Rails

def railItem := "carts:rail"
def detectorItem := "carts:detector_rail"
def poweredItem := "carts:powerrail"
def cartItem := "carts:cart"

def chestCartItem := "carts:chest_cart"
def furnaceCartItem := "carts:furnace_cart"
def isCartItem (n : String) := n == cartItem || n == chestCartItem || n == furnaceCartItem

inductive Dir where
  | north | east | south | west
  deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

def Dir.opposite : Dir → Dir
  | .north => .south | .east => .west | .south => .north | .west => .east

def Dir.delta : Dir → Int × Int
  | .north => (0,-1) | .east => (1,0) | .south => (0,1) | .west => (-1,0)

def Dir.move (d : Dir) (p : Pos) : Pos := ⟨p.x+d.delta.1,p.y,p.z+d.delta.2⟩
def Dir.ofYaw (a : Int) : Dir :=
  match ((a+45)%360/90).toNat with | 0 => .south | 1 => .west | 2 => .north | _ => .east

abbrev Key := Int × Int × Int
def key (p : Pos) : Key := (p.x,p.y,p.z)
def pos (k : Key) : Pos := ⟨k.1,k.2.1,k.2.2⟩

abbrev Shape := Fin 10

structure Layout where
  cells : Std.HashMap Key Dir := ∅
  powered : Std.HashSet Key := ∅

  shapes : Std.HashMap Key Shape := ∅

  charged : Std.HashSet Key := ∅

  powerBytes : Std.HashSet Key := ∅
  detectors : Std.HashSet Key := ∅
  detectorOn : Std.HashSet Key := ∅

  detectorTicks : Array (Key × Nat) := #[]
  deriving Inhabited

instance : ToJson Layout := ⟨fun t =>
  Json.mkObj [("cells",toJson t.cells.toArray),("powered",toJson t.powered.toArray),
    ("shapes",toJson (t.shapes.toArray.map fun (k,s) => (k,s.val))),("charged",toJson t.charged.toArray),
    ("powerBytes",toJson t.powerBytes.toArray),("detectors",toJson t.detectors.toArray),("detectorOn",toJson t.detectorOn.toArray)]⟩
instance : FromJson Layout where
  fromJson? j := do
    let (rows,boosts) ← match j with
      | .arr _ => do pure (← fromJson? (α := Array (Key × Dir)) j,#[])
      | _ => do pure (← j.getObjValAs? (Array (Key × Dir)) "cells", ← j.getObjValAs? (Array Key) "powered")
    let shaped : Array (Key × Nat) := (j.getObjValAs? (Array (Key × Nat)) "shapes").toOption.getD #[]
    let lit : Array Key := (j.getObjValAs? (Array Key) "charged").toOption.getD #[]
    let cells := rows.foldl (fun (m : Std.HashMap Key Dir) (k,d) => m.insert k d) ∅
    let powered := boosts.foldl (fun (m : Std.HashSet Key) k => m.insert k) ∅
    if cells.size != rows.size then throw "Duplicate saved rail"
    if powered.size != boosts.size || !boosts.all cells.contains then throw "Invalid powered rail positions"
    let mut shapes : Std.HashMap Key Shape := ∅
    for (k,v) in shaped do
      if h : v < 10 then
        if !cells.contains k || shapes.contains k then throw "Invalid rail shape"
        shapes := shapes.insert k ⟨v,h⟩
      else throw "Invalid rail shape"
    if !lit.all cells.contains then throw "Invalid charged rail"
    let field {α : Type} [FromJson α] (name : String) : Except String (Array α) :=
      if (j.getObjVal? name).isOk then j.getObjValAs? _ name else pure #[]
    let bytes ← if (j.getObjVal? "powerBytes").isOk then field (α := Key) "powerBytes"
                else pure (lit.filter powered.contains)
    unless bytes.all powered.contains && (Std.HashSet.ofList bytes.toList).size == bytes.size do
      throw "Invalid accelerator metadata positions"
    let detectors : Array Key ← field "detectors"
    let active : Array Key ← field "detectorOn"

    let _ : Array (Key × Nat) ← field "detectorTicks"
    let detectorSet := Std.HashSet.ofList detectors.toList
    let onSet := Std.HashSet.ofList active.toList
    unless detectorSet.size == detectors.size && detectors.all (fun k =>
      cells.contains k && !powered.contains k && (shapes[k]?).all (·.val < 6)) do throw "Invalid detector rails"
    unless onSet.size == active.size && active.all detectorSet.contains do throw "Invalid detector schedule"
    return ⟨cells,powered,shapes,lit.foldl (fun (m : Std.HashSet Key) k => m.insert k) ∅,Std.HashSet.ofList bytes.toList,detectorSet,onSet,#[]⟩

def Layout.has (t : Layout) (p : Pos) := t.cells.contains (key p)
def Layout.isPoweredRail (t : Layout) (p : Pos) : Bool := t.powered.contains (key p)
def Layout.isDetectorRail (t : Layout) (p : Pos) := t.detectors.contains (key p)
def Layout.detectorActive (t : Layout) (p : Pos) := t.detectorOn.contains (key p)
def Layout.straightOnly (t : Layout) (p : Pos) := t.isPoweredRail p || t.isDetectorRail p
def Layout.itemAt (t : Layout) (p : Pos) := if t.isPoweredRail p then poweredItem else if t.isDetectorRail p then detectorItem else railItem

def Layout.put (t : Layout) (p : Pos) (d : Dir) (boost : Bool := false) : Layout :=
  {t with cells := t.cells.insert (key p) d,
          powered := if boost then t.powered.insert (key p) else t.powered.erase (key p),
          powerBytes := t.powerBytes.erase (key p), detectors := t.detectors.erase (key p), detectorOn := t.detectorOn.erase (key p),
          shapes := t.shapes.erase (key p), charged := t.charged.erase (key p)}
def Layout.erase (t : Layout) (p : Pos) : Layout :=
  {t with cells := t.cells.erase (key p),powered := t.powered.erase (key p),
          powerBytes := t.powerBytes.erase (key p), detectors := t.detectors.erase (key p), detectorOn := t.detectorOn.erase (key p),
          shapes := t.shapes.erase (key p),charged := t.charged.erase (key p)}
def Layout.setShape (t : Layout) (p : Pos) (s : Shape) : Layout :=
  if t.has p then {t with shapes := t.shapes.insert (key p) s} else t

def shapePorts : Shape → Dir × Dir
  | 0 => (.north,.south) | 1 => (.west,.east) | 2 => (.west,.east) | 3 => (.west,.east)
  | 4 => (.north,.south) | 5 => (.north,.south) | 6 => (.south,.east) | 7 => (.south,.west)
  | 8 => (.north,.west) | _ => (.north,.east)

def shapeGrade : Shape → Option Dir
  | 2 => some .east | 3 => some .west | 4 => some .north | 5 => some .south | _ => none

theorem shapeGrade_port : ∀ (s : Shape) (d : Dir), shapeGrade s = some d →
    (shapePorts s).1 = d ∨ (shapePorts s).2 = d := by decide

def normalCube (b : Block) : Bool :=
  !b.passable && !b.seeThrough && b != .farmland

def support (w : World) (p : Pos) : Bool :=
  w.get p == .air && normalCube (w.get {p with y := p.y-1})

private def preferred (t : Layout) (p : Pos) : List Dir :=
  let d := t.cells.getD (key p) .south
  let cross : Dir := if d == .north || d == .south then .east else .south
  [d,d.opposite,cross,cross.opposite]

def gradeUp (t : Layout) (p : Pos) : Option Dir :=
  if let some s := t.shapes[key p]? then shapeGrade s else
  let dirs := preferred t p
  let flats := dirs.filter (fun d => t.has (d.move p))
  dirs.find? fun d =>
    let q := d.move p
    (flats.isEmpty || flats == [d.opposite]) && t.has {q with y := q.y+1}

def target (t : Layout) (p : Pos) (d : Dir) : Pos :=
  let q := d.move p
  let lower := {q with y := q.y-1}
  if t.has q then q
  else if t.has {q with y := q.y+1} && gradeUp t p == some d then {q with y := q.y+1}
  else if t.has lower && gradeUp t lower == some d.opposite then lower
  else q

theorem target_grade_bound (t : Layout) (p : Pos) (d : Dir) :
    p.y-1 ≤ (target t p d).y ∧ (target t p d).y ≤ p.y+1 := by
  unfold target
  dsimp only
  repeat' split
  all_goals simp only [Dir.move]; omega

def ports (t : Layout) (p : Pos) : Dir × Dir :=
  if let some s := t.shapes[key p]? then shapePorts s else
  match gradeUp t p with
  | some up => (up,up.opposite)
  | none =>
    let d := t.cells.getD (key p) .south
    let connected := (preferred t p).filter (fun v => t.has (target t p v))
    match connected with
    | a :: b :: _ => if t.straightOnly p then (a,a.opposite) else (a,b)
    | [a] => (a,a.opposite)
    | _ => (d,d.opposite)

def other (s : Dir × Dir) (entry : Dir) : Dir :=
  if entry == s.1 then s.2 else s.1

def hasPort (s : Dir × Dir) (d : Dir) := s.1 == d || s.2 == d

def linked (t : Layout) (p : Pos) (d : Dir) : Bool :=
  let q := target t p d
  t.has p && hasPort (ports t p) d && t.has q && hasPort (ports t q) d.opposite && target t q d.opposite == p

structure FreeMotion where
  x : Int
  y : Int
  z : Int
  vx : Int := 0
  vy : Int := 0
  vz : Int := 0
  grounded : Bool := false
  deriving Inhabited, BEq, ToJson, FromJson

def FreeMotion.valid (m : FreeMotion) : Bool :=
  [m.x,m.y,m.z].all (fun a => 0 ≤ a && a < 1000) &&
  m.vx.natAbs ≤ 400 && m.vy.natAbs ≤ 800 && m.vz.natAbs ≤ 400

structure CartKinematics where
  x : Float
  y : Float
  z : Float
  vx : Float
  vz : Float
  vy : Float := 0
  deriving Inhabited, BEq, Repr

instance : ToJson CartKinematics := ⟨fun m => toJson #[m.x.toBits,m.y.toBits,m.z.toBits,m.vx.toBits,m.vz.toBits,m.vy.toBits]⟩
instance : FromJson CartKinematics where
  fromJson? j := do
    let bits : Array UInt64 ← fromJson? j
    let [x,y,z,vx,vz,vy] := bits.toList.map Float.ofBits | throw "Invalid cart motion"
    unless [x,y,z,vx,vz,vy].all Float.isFinite do throw "Non-finite cart motion"
    unless (vx*vx+vz*vz).isFinite && vy.abs ≤ 10 do throw "Invalid cart velocity"
    return ⟨x,y,z,vx,vz,vy⟩

inductive Passenger where
  | pig | cow | sheep | walker | skeleton | spider | resident (id : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

structure Cart where
  cell : Pos
  entry : Dir := .north
  phase : Nat := 500
  speed : Int := 0
  damage : VehicleDamage.Counter := 0
  freeMotion : Option FreeMotion := none
  cargo : Option (Array Crafting.Stack) := none
  betaMotion : Option CartKinematics := none
  passenger : Option Passenger := none

  earlierMobs : Option (Array Passenger) := none
  playerEarlier : Bool := true
  engine : Option FurnaceCart.Engine := none
  deriving Inhabited, BEq, ToJson

def Cart.rideable (c : Cart) := c.cargo.isNone && c.engine.isNone

instance : FromJson Cart where
  fromJson? j := do
    let fields ← j.getObj?
    let damage ← if fields.contains "damage" then j.getObjValAs? VehicleDamage.Counter "damage" else pure 0
    let freeMotion ← if fields.contains "freeMotion" then j.getObjValAs? (Option FreeMotion) "freeMotion" else pure none
    if freeMotion.any (fun m => !m.valid) then throw "Invalid off-rail cart"
    let betaMotion ← if fields.contains "betaMotion" then j.getObjValAs? (Option CartKinematics) "betaMotion" else pure none
    let cargo : Option (Array Crafting.Stack) ← if fields.contains "cargo" then j.getObjValAs? _ "cargo" else pure none
    if cargo.any (fun cells => cells.size != 27 || !cells.all Slots.valid) then throw "Invalid cargo inventory"
    let cell : Pos ← j.getObjValAs? Pos "cell"
    if let some m := betaMotion then
      if (m.x-cell.x.toInt64.toFloat).abs > 1.001 ||
          (m.z-cell.z.toInt64.toFloat).abs > 1.001 || (m.y-cell.y.toInt64.toFloat).abs > 2 then
        throw "Cart motion outside its rail cell"
    let passenger ← if fields.contains "passenger" then j.getObjValAs? (Option Passenger) "passenger" else pure none
    if cargo.isSome && passenger.isSome then throw "A storage cart cannot carry a passenger"
    let engine ← if fields.contains "engine" then j.getObjValAs? (Option FurnaceCart.Engine) "engine" else pure none
    if engine.isSome && (passenger.isSome || cargo.isSome) then throw "Furnace cart has incompatible contents"
    let earlierMobs ← if fields.contains "earlierMobs" then j.getObjValAs? (Option (Array Passenger)) "earlierMobs" else pure none
    let playerEarlier ← if fields.contains "playerEarlier" then j.getObjValAs? Bool "playerEarlier" else pure true
    return {engine,passenger,earlierMobs,playerEarlier,freeMotion,betaMotion,cargo,cell,entry := ← j.getObjValAs? Dir "entry",
            phase := ← j.getObjValAs? Nat "phase",speed := ← j.getObjValAs? Int "speed",damage}

def carrying (carts : Array Cart) (mob : Passenger) : Bool := carts.any (·.passenger == some mob)

def Cart.exit (t : Layout) (c : Cart) := other (ports t c.cell) c.entry

def Cart.xy (t : Layout) (c : Cart) : Int × Int :=
  if let some m := c.freeMotion then (c.cell.x*1000+m.x,c.cell.z*1000+m.z) else
  if let some m := c.betaMotion then ((m.x*1000).round.toInt64.toInt,(m.z*1000).round.toInt64.toInt) else
  let n : Int := min 1000 c.phase
  let d := c.entry.delta
  let e := (c.exit t).delta
  let offset := fun (a b : Int) => (a*(1000-n)*(1000-n)+b*n*n)/2000
  (c.cell.x*1000+500+offset d.1 e.1,c.cell.z*1000+500+offset d.2 e.2)

def Cart.grade (t : Layout) (c : Cart) : Int :=
  if c.freeMotion.isSome then 0 else
  match gradeUp t c.cell with
  | none => 0
  | some d => if d == c.entry then -1 else 1

def Cart.height (t : Layout) (c : Cart) : Int :=
  if let some m := c.freeMotion then c.cell.y*1000+m.y%1000 else
  let n : Int := min 1000 c.phase
  let g := c.grade t
  c.cell.y*1000 + (if g == 0 then 0 else if g > 0 then n else 1000-n)

theorem Cart.height_bounded (t : Layout) (c : Cart) :
    c.cell.y*1000 ≤ c.height t ∧ c.height t ≤ (c.cell.y+1)*1000 := by
  have bound : ((min 1000 c.phase : Nat) : Int) ≤ 1000 := by omega
  unfold Cart.height
  dsimp only
  repeat' split
  all_goals omega

theorem Cart.height_on_grade (t : Layout) (c : Cart) (up : Dir) (h : gradeUp t c.cell = some up) (onRail : c.freeMotion = none) :
    c.height t = c.cell.y*1000 +
      (if up == c.entry then 1000-(min 1000 c.phase : Nat) else (min 1000 c.phase : Nat) : Int) := by
  cases entry : up == c.entry <;> simp [Cart.height,Cart.grade,h,entry,onRail] <;> omega

def Cart.seat (t : Layout) (c : Cart) : Physics.Body :=
  let (x,z) := c.xy t
  let n := min 1000 c.phase

  let lift := if c.grade t == 0 then 0 else min 50 (min n (1000-n))
  {x,y := c.height t+250+lift,z,grounded := true}

def Cart.flip (t : Layout) (c : Cart) : Cart :=
  {c with entry := c.exit t, phase := 1000-c.phase}

def fits (t : Layout) (w : World) (c : Cart) : Bool := Id.run do
  let (x,z) := c.xy t
  if c.freeMotion.isSome then
    let y := c.height t
    return Physics.clearVolume w (x-490) (x+490) y (y+700) (z-490) (z+490) && Physics.canOccupy w (c.seat t)
  if !(support w c.cell && Physics.canOccupy w (c.seat t)) then return false
  let high := (gradeUp t c.cell).map Dir.delta
  for dx in [-440,440] do
    for dz in [-440,440] do
      let shift := high.elim 0 (fun (a,b) => dx*a+dz*b)
      let h := max (1000*c.cell.y) (min (1000*c.cell.y+1000) (c.height t+shift))
      for y in [h,h+620] do
        if !(w.get ⟨(x+dx)/1000,y/1000,(z+dz)/1000⟩).passable then return false
  return true

private def forward (t : Layout) (c : Cart) (delta : Nat) : Cart :=
  let n := c.phase+delta
  if n < 1000 then {c with phase := n} else
    let d := c.exit t
    if linked t c.cell d then {c with cell := target t c.cell d,entry := d.opposite,phase := n-1000}
    else {c with phase := 999,speed := 0}

theorem forward_linked (t : Layout) (c : Cart) (n : Nat) (h : (forward t c n).cell ≠ c.cell) :
    linked t c.cell (c.exit t) = true ∧ (forward t c n).cell = target t c.cell (c.exit t) := by
  by_cases splitCell : c.phase+n < 1000 <;> by_cases edge : linked t c.cell (c.exit t) <;> simp_all [forward] <;> split <;> simp_all <;> omega

private def roll (t : Layout) (c : Cart) (speed : Int) : Cart :=
  let v := {c with speed}
  if speed < 0 then (forward t (v.flip t) speed.natAbs).flip t else forward t v speed.natAbs

def engineSpeed (t : Layout) (c : Cart) (throttle : Int) : Int :=
  let friction := if throttle == 0 then c.speed.sign else 0
  max (-120) (min 120 (c.speed-friction-3*c.grade t+5*(max (-1) (min 1 throttle))))

private theorem roll_linked (t : Layout) (c : Cart) (speed : Int)
    (h : (roll t c speed).cell ≠ c.cell) :
    ∃ d, linked t c.cell d = true ∧ (roll t c speed).cell = target t c.cell d := by
  let v : Cart := {c with speed}
  by_cases neg : speed < 0
  · have same : (roll t c speed).cell = (forward t (v.flip t) speed.natAbs).cell := by simp [roll,neg,v,Cart.flip]
    have diff : (forward t (v.flip t) speed.natAbs).cell ≠ (v.flip t).cell := fun e => h (same.trans e)
    obtain ⟨link,cell⟩ := forward_linked t (v.flip t) speed.natAbs diff
    exact ⟨(v.flip t).exit t,link,same.trans cell⟩
  · have same : (roll t c speed).cell = (forward t v speed.natAbs).cell := by simp [roll,neg,v]
    have diff : (forward t v speed.natAbs).cell ≠ v.cell := fun e => h (same.trans e)
    obtain ⟨link,cell⟩ := forward_linked t v speed.natAbs diff
    exact ⟨v.exit t,link,same.trans cell⟩

def driveAtSpeed (t : Layout) (w : World) (occupied : Cart → Bool) (c : Cart) (speed : Int) : Cart :=
  let next := roll t c speed
  if fits t w next && !occupied next then next else {c with speed := 0}

theorem driveAtSpeed_clear (t : Layout) (w : World) (occ : Cart → Bool) (c : Cart) (speed : Int)
    (h : fits t w c = true) : fits t w (driveAtSpeed t w occ c speed) = true := by
  unfold driveAtSpeed
  dsimp only
  split
  · rename_i h; exact (Bool.and_eq_true_iff.mp h).1
  · exact h

theorem driveAtSpeed_linked (t : Layout) (w : World) (occ : Cart → Bool) (c : Cart) (speed : Int)
    (h : (driveAtSpeed t w occ c speed).cell ≠ c.cell) :
    ∃ d, linked t c.cell d = true ∧ (driveAtSpeed t w occ c speed).cell = target t c.cell d := by
  by_cases ok : fits t w (roll t c speed) && !occ (roll t c speed)
  · simp [driveAtSpeed,ok] at *
    exact roll_linked t c speed h
  · simp [driveAtSpeed,ok] at h

def drive (t : Layout) (w : World) (occupied : Cart → Bool) (c : Cart) (throttle : Int) : Cart :=
  driveAtSpeed t w occupied c (engineSpeed t c throttle)

theorem drive_linked (t : Layout) (w : World) (occ : Cart → Bool) (c : Cart) (gas : Int)
    (h : (drive t w occ c gas).cell ≠ c.cell) :
    ∃ d, linked t c.cell d = true ∧ (drive t w occ c gas).cell = target t c.cell d :=
  driveAtSpeed_linked t w occ c _ h

theorem drive_clear (t : Layout) (w : World) (occ : Cart → Bool) (c : Cart) (gas : Int)
    (h : fits t w c = true) : fits t w (drive t w occ c gas) = true :=
  driveAtSpeed_clear t w occ c _ h

end Rails
end Voxel
