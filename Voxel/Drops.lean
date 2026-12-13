import Voxel.Crafting
import Voxel.Physics
import Voxel.ThrowMotion

namespace Voxel.Drops
open Lean Physics

structure Item where
  name : String
  count : Nat
  x : Int
  y : Int
  z : Int
  vy : Int := 0
  delay : Nat := 10
  wear : Nat := 0
  vx : Int := 0
  vz : Int := 0
  throwPhase : Option Nat := none
  ageSteps : Nat := 0
  hoverSeed : Nat := (hash (name,x,y,z,vx,vy,vz)).toNat % 65536
  deriving Inhabited, Repr, BEq, ToJson

instance : FromJson Item where
  fromJson? j := do
    let current := (Json.mkObj [("ageSteps",toJson (0 : Nat)),("throwPhase",Json.null),("wear", toJson (0 : Nat)),("vx",toJson (0 : Int)),("vz",toJson (0 : Int))]).mergeObj j
    let phase ← current.getObjValAs? (Option Nat) "throwPhase"
    if phase.any (· ≥ 5) then throw "Invalid thrown item clock"
    let item : Item := {
            ageSteps := ← current.getObjValAs? Nat "ageSteps", throwPhase := phase,
            name := ← j.getObjValAs? String "name", count := ← j.getObjValAs? Nat "count",
            x := ← j.getObjValAs? Int "x", y := ← j.getObjValAs? Int "y", z := ← j.getObjValAs? Int "z",
            vy := ← j.getObjValAs? Int "vy", delay := ← j.getObjValAs? Nat "delay",
            wear := ← current.getObjValAs? Nat "wear",
            vx := ← current.getObjValAs? Int "vx",vz := ← current.getObjValAs? Int "vz"}
    match j.getObjVal? "hoverSeed" with
    | .error _ => return item
    | .ok v => return {item with hoverSeed := ← fromJson? v}

def spawn (items : Array Item) (p : Pos) (name : String) (count : Nat := 1) : Array Item :=
  if name.isEmpty || count == 0 then items else
    let item : Item := {name,count,x := 1000*p.x+500,y := 1000*p.y+400,z := 1000*p.z+500}
    match items.findIdx? (fun d => d.name == name && d.wear == 0 && d.x == item.x && d.y == item.y && d.z == item.z) with
    | none => items.push item
    | some i => items.modify i fun d => {d with count := d.count+count, delay := max d.delay 10}

private def solidBelow (w : World) (d : Item) (y : Int) : Bool :=
  let x0 := (d.x-125)/1000; let x1 := (d.x+124)/1000
  let z0 := (d.z-125)/1000; let z1 := (d.z+124)/1000
  let solid := fun x z => !(w.get ⟨x,y,z⟩).passable
  solid x0 z0 || (x1 != x0 && solid x1 z0) ||
    (z1 != z0 && solid x0 z1) || (x1 != x0 && z1 != z0 && solid x1 z1)

def toss (items : Array Item) (body : Body) (yaw pitch : Int) (time : Nat)
    (stack : Crafting.Stack) : Array Item :=
  if stack.name.isEmpty || stack.count == 0 then items else
    let seed := hash (time,items.size,body.x,body.y,body.z)
    let (vx,vy,vz) := ThrowMotion.launch yaw pitch seed
    items.push {name := stack.name, count := stack.count, wear := stack.wear,
                x := body.x, y := body.y+1315, z := body.z, vx,vy,vz,delay := 100,throwPhase := some 0}

private def driftClear (w : World) (d : Item) (x z : Int) : Bool :=
  let next := {d with x,z}
  !solidBelow w next (d.y/1000) && !solidBelow w next ((d.y+249)/1000)

private def legacyFall (w : World) (d : Item) : ThrowMotion.Motion :=
  let sample := d.y+125
  let cell := Pos.mk (d.x/1000) (sample/1000) (d.z/1000)
  let wet := Physics.waterAt w d.x sample d.z
  let (dx,dz) := if wet then Physics.currentAt w cell else (0,0)
  let dx := dx+(max (-10000) (min 10000 d.vx)).tdiv 50
  let dz := dz+(max (-10000) (min 10000 d.vz)).tdiv 50
  let x := if dx != 0 && driftClear w d (d.x+dx) d.z then d.x+dx else d.x
  let z := if dz != 0 && driftClear w d x (d.z+dz) then d.z+dz else d.z
  let vy := if wet then
    let buoyancy := match w.get cell with | .flowing _ true => -220 | _ => 220
    max (-800) (min 900 ((d.vy*3).tdiv 4+buoyancy))
    else max (-25000) (min 10000 (d.vy-500))
  let next := d.y+vy/50
  let atXZ := {d with x,z}
  let down := vy < 0 && solidBelow w atXZ (next/1000)
  let up := vy > 0 && solidBelow w atXZ ((next+249)/1000)
  let y := if down then min d.y ((next/1000+1)*1000)
           else if up then max d.y (((next+249)/1000)*1000-250) else next
  let drag : Int := if down then 80 else 99
  { x, y, z
    vy := if up || down then 0 else vy
    vx := if x == d.x && dx != 0 then 0 else (d.vx*drag).tdiv 100
    vz := if z == d.z && dz != 0 then 0 else (d.vz*drag).tdiv 100}

private def fall (w : World) (d : Item) : Item :=
  let (m,phase) := match d.throwPhase with
    | none => (legacyFall w d,none)
    | some phase =>
      let clock := phase+2
      let m : ThrowMotion.Motion := ⟨d.x,d.y,d.z,d.vx,d.vy,d.vz⟩
      let moved := if Physics.waterAt w d.x (d.y+125) d.z then legacyFall w d
                   else if clock ≥ 5 then ThrowMotion.step w m else m
      (moved,some (clock%5))
  {d with x := m.x,y := m.y,z := m.z,vx := m.vx,vy := m.vy,vz := m.vz,
          delay := d.delay-1,throwPhase := phase,ageSteps := d.ageSteps+1,hoverSeed := d.hoverSeed}

def settle (w : World) (items : Array Item) : Array Item := items.map (fall w)

private def accessible (w : World) (player : Body) (d : Item) : Bool :=
  let dx := player.x-d.x; let dz := player.z-d.z
  let y := d.y+125
  let dy := max 0 (max (player.y-y) (y-player.y-height))
  dx*dx+dy*dy+dz*dz ≤ 1562500 &&
    Sight.clear w (player.x, max (player.y+1) (min (player.y+height-1) y), player.z) (d.x,y,d.z)

structure Report (α : Type) where
  bag : α
  items : Array Item
  accepted : Nat
  collected : List Crafting.Stack := []

private def visit (w : World) (player : Body) (pickup : α → Crafting.Stack → α × Nat)
    (r : Report α) (original : Item) : Report α :=
  let d := fall w original
  if d.delay > 0 || !accessible w player d then {r with items := r.items.push d} else
    let (bag, n) := pickup r.bag {name := d.name, count := d.count, wear := d.wear}
    let taken := min n d.count
    let left := d.count-taken
    let items := if left == 0 then r.items else r.items.push {d with count := left}
    let collected := if taken == 0 then r.collected else
      {name := d.name, count := taken, wear := d.wear} :: r.collected
    ⟨bag, items, r.accepted+taken, collected⟩

def tickReport (w : World) (player : Body) (items : Array Item) (bag : α)
    (pickup : α → Crafting.Stack → α × Nat) : Report α :=
  items.foldl (visit w player pickup) ⟨bag,#[],0,[]⟩

def tick (w : World) (player : Body) (items : Array Item) (bag : α)
    (pickup : α → Crafting.Stack → α × Nat) : α × Array Item :=
  let r := tickReport w player items bag pickup
  (r.bag,r.items)

def quantity (items : Array Item) : Nat := (items.toList.map Item.count).sum

@[simp] private theorem quantity_push (xs : Array Item) (d : Item) :
    quantity (xs.push d) = quantity xs + d.count := by simp [quantity]

theorem toss_quantity (items : Array Item) (body : Body) (yaw pitch : Int) (time : Nat) (stack : Crafting.Stack)
    (valid : stack.name.isEmpty = false) :
    quantity (toss items body yaw pitch time stack) = quantity items + stack.count := by
  by_cases empty : stack.count = 0 <;> simp [toss,valid,empty]

private def units (name : String) (wear : Nat) (n : String) (v count : Nat) : Nat :=
  if n == name && v == wear then count else 0

def quantityOf (items : Array Item) (name : String) (wear : Nat) : Nat :=
  (items.toList.map fun d => units name wear d.name d.wear d.count).sum

theorem settle_preserves (w : World) (xs : Array Item) (name : String) (wear : Nat) :
    quantityOf (settle w xs) name wear = quantityOf xs name wear := by
  simp [quantityOf,settle,List.map_map,Function.comp_def,fall]

def collectedOf (stacks : List Crafting.Stack) (name : String) (wear : Nat) : Nat :=
  (stacks.map fun s => units name wear s.name s.wear s.count).sum

theorem toss_quantityOf (items : Array Item) (body : Body) (yaw pitch : Int) (time : Nat)
    (stack : Crafting.Stack) (valid : stack.name.isEmpty = false) (name : String) (wear : Nat) :
    quantityOf (toss items body yaw pitch time stack) name wear = quantityOf items name wear +
      (if stack.name == name && stack.wear == wear then stack.count else 0) := by
  by_cases empty : stack.count = 0 <;> simp [toss,valid,empty,quantityOf,units]

private theorem quantity_modify (xs : List Item) (i n : Nat) (f : Item → Item)
    (valid : i < xs.length) (adds : ∀ d, (f d).count = d.count+n) :
    ((xs.modify i f).map Item.count).sum = (xs.map Item.count).sum+n := by
  induction xs generalizing i with
  | nil => simp at valid
  | cons x xs ih =>
    cases i with
    | zero => simp [adds]; omega
    | succ i =>
      have hi : i < xs.length := by simpa using valid
      simp [ih i hi]; omega

theorem spawn_quantity (items : Array Item) (p : Pos) (name : String) (n : Nat)
    (valid : name.isEmpty = false) : quantity (spawn items p name n) = quantity items+n := by
  by_cases zero : n = 0
  · simp [spawn,zero]
  · simp only [spawn,valid, beq_eq_false_iff_ne.mpr zero, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    split
    · simp
    · rename_i i found
      simp only [quantity,Array.toList_modify]
      apply quantity_modify
      · simpa using (Array.findIdx?_eq_some_iff_findIdx_eq.mp found).1
      · intro; rfl

private theorem fall_count (w : World) (d : Item) : (fall w d).count = d.count := by
  rfl

private theorem visit_quantity (w : World) (p : Body) (pickup : α → Crafting.Stack → α × Nat)
    (r : Report α) (d : Item) :
    let after := visit w p pickup r d
    quantity after.items + after.accepted = quantity r.items + r.accepted + d.count := by
  simp only [visit]
  split
  · simp [fall_count]; omega
  · dsimp only
    split <;> simp_all [fall_count] <;> omega

theorem tick_quantity (w : World) (p : Body) (items : Array Item) (bag : α)
    (pickup : α → Crafting.Stack → α × Nat) :
    let r := tickReport w p items bag pickup
    quantity r.items + r.accepted = quantity items := by
  have balance (xs : List Item) (r : Report α) :
      let final := xs.foldl (visit w p pickup) r
      quantity final.items + final.accepted = quantity r.items + r.accepted + (xs.map Item.count).sum := by
    induction xs generalizing r with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, visit_quantity]
      omega
  simpa [tickReport, quantity, Array.foldl_toList] using balance items.toList ⟨bag,#[],0,[]⟩

private theorem fall_id (w : World) (d : Item) :
    (fall w d).name = d.name ∧ (fall w d).wear = d.wear := by
  exact ⟨rfl,rfl⟩

@[simp] private theorem quantityOf_push (xs : Array Item) (d : Item) (name : String) (wear : Nat) :
    quantityOf (xs.push d) name wear = quantityOf xs name wear + units name wear d.name d.wear d.count := by
  simp [quantityOf]

private theorem visit_quantityOf (w : World) (p : Body) (pickup : α → Crafting.Stack → α × Nat)
    (r : Report α) (d : Item) (name : String) (wear : Nat) :
    let after := visit w p pickup r d
    quantityOf after.items name wear + collectedOf after.collected name wear =
      quantityOf r.items name wear + collectedOf r.collected name wear + units name wear d.name d.wear d.count := by
  obtain ⟨hn,hw⟩ := fall_id w d
  simp only [visit]
  split
  · simp [hn,hw,fall_count]; omega
  · dsimp only
    by_cases hname : d.name = name <;> by_cases hwear : d.wear = wear <;>
      first | subst name | skip
    all_goals first | subst wear | skip
    all_goals split <;> split <;> simp_all [fall_count,units,collectedOf] <;> omega

theorem tick_quantityOf (w : World) (p : Body) (items : Array Item) (bag : α)
    (pickup : α → Crafting.Stack → α × Nat) (name : String) (wear : Nat) :
    let r := tickReport w p items bag pickup
    quantityOf r.items name wear + collectedOf r.collected name wear = quantityOf items name wear := by
  have balance (xs : List Item) (r : Report α) :
      let final := xs.foldl (visit w p pickup) r
      quantityOf final.items name wear + collectedOf final.collected name wear =
        quantityOf r.items name wear + collectedOf r.collected name wear +
        (xs.map fun d => units name wear d.name d.wear d.count).sum := by
    induction xs generalizing r with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, visit_quantityOf]
      omega
  simpa [tickReport, quantityOf, collectedOf, Array.foldl_toList] using balance items.toList ⟨bag,#[],0,[]⟩

theorem tick_measured (w : World) (p : Body) (items : Array Item) (bag : α)
    (pickup : α → Crafting.Stack → α × Nat) (measure : α → Nat) (name : String) (wear : Nat)
    (credits : ∀ b v, measure (pickup b v).1 = measure b +
      (if v.name = name ∧ v.wear = wear then min (pickup b v).2 v.count else 0)) :
    let r := tickReport w p items bag pickup
    measure r.bag + quantityOf r.items name wear = measure bag + quantityOf items name wear := by
  have one (r : Report α) (o : Item) :
      let next := visit w p pickup r o
      measure next.bag + collectedOf r.collected name wear =
      measure r.bag + collectedOf next.collected name wear := by
    simp only [visit]
    split
    · rfl
    · dsimp only
      rw [credits]
      split <;> split <;> simp_all [collectedOf,units] <;> omega
  have many (xs : List Item) (r : Report α) :
      let final := xs.foldl (visit w p pickup) r
      measure final.bag + collectedOf r.collected name wear =
      measure r.bag + collectedOf final.collected name wear := by
    induction xs generalizing r with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have h := ih (visit w p pickup r x)
      have h' := one r x
      omega
  have ledger := many items.toList ⟨bag,#[],0,[]⟩
  have inventory : measure (tickReport w p items bag pickup).bag =
      measure bag + collectedOf (tickReport w p items bag pickup).collected name wear := by
    simpa [tickReport,Array.foldl_toList,collectedOf] using ledger
  have ground := tick_quantityOf w p items bag pickup name wear
  omega

end Voxel.Drops
