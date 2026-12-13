import Voxel.ChestImport
import Voxel.CartMotion

namespace Voxel.Minecraft.CartImport

private def double (t : Nbt.Tag) : Except String Float := do
  let .realBits bits := t | throw "Expected minecart NBT double"
  let x := Float.ofBits bits
  unless x.isFinite do throw "Non-finite minecart NBT double"
  return x

private def vector (e : Nbt.Tag) (name : String) : Except String (Float × Float × Float) := do
  let some t := (e.field name).bind Nbt.Tag.array? | throw s!"Missing minecart {name}"
  let [x,y,z] := t.toList | throw s!"Invalid minecart {name}"
  return (← double x,← double y,← double z)

def read (root : Nbt.Tag) (rails : Rails.Layout) (cx cz : Int) (initial : Array Rails.Cart)
    (tally : ChestImport.Tally) : Except String (Array Rails.Cart × ChestImport.Tally) := do
  let data := (root.field "Level").getD root
  let some records := data.field "Entities" | return (initial,tally)
  let some entities := records.array? | throw "Invalid Minecraft entity list"
  let version := ((root.field "DataVersion").bind Nbt.Tag.int?).getD 0
  let mut carts := initial
  let mut notes := tally
  for entity in entities do
    unless (entity.field "id").bind Nbt.Tag.str? == some "Minecart" do continue
    let kind := ((entity.field "Type").bind Nbt.Tag.int?).getD 0
    unless 0 ≤ kind && kind ≤ 2 do
      let reason := s!"unsupported Minecraft minecart Type {kind}"
      notes := notes.insert reason (notes[reason]?.getD 0 + 1)
      continue
    let (x,y,z) ← vector entity "Pos"
    let (vx,vy,vz) ← vector entity "Motion"
    unless x.abs ≤ 30000000 && z.abs ≤ 30000000 && y.abs ≤ 30000000 &&
      x.floor.toInt64.toInt / 16 == cx && z.floor.toInt64.toInt / 16 == cz do
      throw "Minecart outside owning Minecraft chunk"
    let velocity := fun (v : Float) => if v.abs > 10 then 0 else v
    let m : Rails.CartKinematics := ⟨x,y,z,velocity vx,velocity vz,velocity vy⟩
    let ground := (entity.field "OnGround").bind Nbt.Tag.int? == some 1
    let mut cart := CartMotion.fromDisk rails m ground
    if kind == 1 then
      let (slots,next) ← ChestImport.readSlots "chest minecart" 27 entity version notes
      notes := next
      cart := {cart with cargo := some slots}
    else if kind == 2 then
      let fuel := ((entity.field "Fuel").bind Nbt.Tag.int?).getD 0
      unless -32768 ≤ fuel && fuel ≤ 32767 do throw "Invalid furnace cart fuel"
      let push := fun name => (entity.field name).mapM double
      let dx := (← push "PushX").getD 0
      let dz := (← push "PushZ").getD 0
      unless (dx*dx+dz*dz).isFinite do throw "Invalid furnace cart push"

      let rng := JavaRandom.seed (hash (x.toBits,y.toBits,z.toBits,carts.size)).toNat
      cart := {cart with engine := some {fuel := fuel.toInt32,pushX := dx,pushZ := dz,rng}}
    carts := carts.push {cart with earlierMobs := some #[],playerEarlier := false}
  return (carts,notes)

end Voxel.Minecraft.CartImport
