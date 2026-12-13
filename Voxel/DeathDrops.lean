import Voxel.SlotProofs

namespace Voxel.DeathDrops
open Crafting

def reserved (w : WorkbenchState) : Array Stack := w.cells ++ #[w.held] ++ w.overflow

def ownedWith (s : Session) (armour : Array Stack) : Array Stack :=
  let w := Workbench.layout s
  w.slots ++ (reserved w ++ armour)

def owned (s : Session) := ownedWith s s.armour

private def velocity (view : Option (Int × Int)) (seed : UInt64) : Int × Int × Int :=
  let unit := fun (shift : Nat) => ((seed.toNat/2^shift)%65536).toFloat/65536
  match view with
  | some (yaw,pitch) => ThrowMotion.launch yaw pitch seed
  | none =>
    let angle := unit 0*(2*3.141592653589793)
    let speed := ((seed >>> 16).toNat%10000).toFloat
    ((-angle.sin*speed).round.toInt64.toInt,4000,(angle.cos*speed).round.toInt64.toInt)

private def throwStack (body : Physics.Body) (serial : Nat) (view : Option (Int × Int))
    (out : Array Drops.Item) (stack : Stack) : Array Drops.Item :=
  if stack.count == 0 then out else
    let (vx,vy,vz) := velocity view (hash (serial,out.size,body.x,body.y,body.z))
    out.push {
      name := stack.name,count := stack.count,wear := stack.wear
      x := body.x,y := body.y+1315,z := body.z,vx,vy,vz,delay := 100}

def scatter (body : Physics.Body) (serial : Nat) (view : Option (Int × Int)) (items : Array Stack) (out : Array Drops.Item) :=
  items.foldl (throwStack body serial view) out

theorem scatter_count (body : Physics.Body) (serial : Nat) (view : Option (Int × Int)) (items : Array Stack) (out : Array Drops.Item) :
    Drops.quantity (scatter body serial view items out) = Drops.quantity out + ChestSpill.count items := by
  have fold (xs : List Stack) (ds : Array Drops.Item) :
      Drops.quantity (xs.foldl (throwStack body serial view) ds) = Drops.quantity ds + (xs.map Stack.count).sum := by
    induction xs generalizing ds with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons]
      rw [ih]
      unfold throwStack
      split <;> simp_all [Drops.quantity] <;> omega
  simpa [scatter,ChestSpill.count,Array.foldl_toList] using fold items.toList out

theorem scatter_identity (body : Physics.Body) (serial : Nat) (view : Option (Int × Int)) (items : Array Stack) (out : Array Drops.Item)
    (name : String) (wear : Nat) : Drops.quantityOf (scatter body serial view items out) name wear =
      Drops.quantityOf out name wear + Slots.stock items name wear := by
  have fold (xs : List Stack) (ds : Array Drops.Item) :
      Drops.quantityOf (xs.foldl (throwStack body serial view) ds) name wear =
        Drops.quantityOf ds name wear + (xs.map (fun x => Slots.quantity x name wear)).sum := by
    induction xs generalizing ds with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons]
      rw [ih]
      unfold throwStack
      split
      · rename_i zero
        simp [Slots.quantity,beq_iff_eq.mp zero]
      · simp only [Drops.quantityOf,Array.toList_push,List.map_append,List.map_cons,List.map_nil,
            List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
        change (_ + (if x.name == name && x.wear == wear then x.count else 0)) + _ = _
        simp [Slots.quantity,Nat.add_assoc]
  simpa [scatter,Slots.stock,Array.foldl_toList] using fold items.toList out

def emit (before moved : Session) (body : Physics.Body) :=
  let w := Workbench.layout before
  let bag := w.slots ++ moved.armour ++ w.overflow
  let loose := scatter body moved.deaths none bag before.drops
  scatter body moved.deaths (some (before.yaw,before.pitch)) (#[w.held] ++ w.cells) loose

theorem emit_count (before moved : Session) (body : Physics.Body) :
    Drops.quantity (emit before moved body) = Drops.quantity before.drops +
      ChestSpill.count (ownedWith before moved.armour) := by
  simp [emit,scatter_count,ownedWith,reserved,ChestSpill.count]
  omega

theorem emit_identity (before moved : Session) (body : Physics.Body) (name : String) (wear : Nat) :
    Drops.quantityOf (emit before moved body) name wear = Drops.quantityOf before.drops name wear +
      Slots.stock (ownedWith before moved.armour) name wear := by
  simp [emit,scatter_identity,ownedWith,reserved,Slots.stock]
  omega

def release (before moved : Session) (body : Physics.Body) : Session :=
  {moved with
    drops := emit before moved body
    game := {moved.game with inventory := {}}
    crafting := {slots := Slots.blank,hotbar := (Workbench.layout before).hotbar}
    armour := Armour.blank, armourCarry := 0
    apples := 0, pickWear := 0, stoneWear := 0, ridingCart := none
    openBench := none, openCart := none, openChest := none, chestOwners := none, openFurnace := none}

theorem released_empty (before moved : Session) (body : Physics.Body) :
    Workbench.items (release before moved body) = Slots.blank := by
  simp [release,Workbench.items,Workbench.layout,Slots.blank]

theorem released_no_owned (before moved : Session) (body : Physics.Body) :
    ChestSpill.count (owned (release before moved body)) = 0 := by
  simp [owned,ownedWith,reserved,release,Workbench.layout,Slots.blank,Crafting.emptyGrid,ChestSpill.count,Armour.blank]

end Voxel.DeathDrops
