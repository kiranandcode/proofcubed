import Voxel.NativeCanvas
import Voxel.FieldDomains
import Voxel.Fishing
import Voxel.BoatMesh
import Voxel.RailMesh
import Voxel.ThrowMotion

namespace Voxel.Native.FieldNotebook
open Geometry

inductive Subject where | block (b : Block) | walker | skeleton | cow | pig | death (kind : DeathPose.Kind) (age : Nat)
  | caughtFish (tick : Nat) | fishMeal (progress : Nat) (ready : Bool) | flight (tick : Nat) | harvest (item : String) (count : Nat) | boat | cart | text
  | grazing (samples : Array Pos) (current winner : Pos)
  | detector (first second : Int) (count : Nat) (lit : Bool)
  | spawnerBatch (births : Nat)
  | clickStacks (pack cursor grid : Nat)
  deriving BEq, Inhabited

structure Inspector where
  binder : String
  domain : String
  value : String
  subject : Subject := .text
  index : Nat := 0
  count : Nat := 1
  exhaustive : Bool := false
  deriving Inhabited

private def component (mesh : ByteArray) (i : Nat) : Float :=
  let b := fun j => mesh[i+j]!.toUInt32
  Float32.toFloat (Float32.ofBits (b 0 ||| b 1 <<< 8 ||| b 2 <<< 16 ||| b 3 <<< 24))

private def projectMesh (v : Canvas) (out mesh : ByteArray) (x y scale : Float) := Id.run do
  let read := fun i => (⟨component mesh i,component mesh (i+4),component mesh (i+8)⟩ : Vec3)
  let pos := fun (p : Vec3) => v.pos (x+scale*p.x) (y+scale*(0.34*p.z-0.94*p.y))
  let depth := fun (p : Vec3) => 0.94*p.z+0.34*p.y
  let mut faces : Array (Float × Nat) := #[]
  for face in [:mesh.size/144] do
    let k := face*144
    faces := faces.push (depth (read k)+depth (read (k+48)),k)
  let mut out := out
  for (_,k) in faces.qsort (fun a b => a.1 < b.1) do
    let uv : RectUV := ⟨component mesh (k+12),component mesh (k+16),component mesh (k+60),component mesh (k+64)⟩
    out := quad out (pos (read k)) (pos (read (k+24))) (pos (read (k+48))) (pos (read (k+120)))
      uv (component mesh (k+20))
  return out

private def blockMesh (b : Block) (theta : Float) := Id.run do
  let h := if b.isWater then b.waterHeight.toInt64.toFloat/1000 else if b.isLava then b.lavaNinths.toFloat/9 else if b == .farmland then 0.9375 else 1
  let rotate := fun (p : Vec3) => (⟨p.x*theta.cos+p.z*theta.sin,p.y,p.z*theta.cos-p.x*theta.sin⟩ : Vec3)
  let mut mesh := ByteArray.empty
  for side in [Side.xn,.xp,.zn,.zp,.yn,.yp] do
    let (a,c,d,e) := corners ⟨-0.5,0,-0.5⟩ side 1 h 1
    let face := match side with | .yp | .yn => Face.top | .xn | .xp => .left | _ => .right
    let uv := if side == .yn then bottomTile b else tile b face
    let light := match side with | .yp => 1 | .xn | .xp => 0.78 | .yn => 0.57 | _ => 0.9
    mesh := quad mesh (rotate a) (rotate c) (rotate d) (rotate e) uv light
  return mesh

def catchTrace : Array Drops.Item := Id.run do
  let pos : Pos := ⟨5,22,0⟩
  let water := World.empty.set ⟨0,21,0⟩ .water
  let floor := (List.range 8).foldl (fun w x => w.set ⟨x,20,0⟩ .stone) water
  let s : Session := {player := pos, body := some (Physics.spawn pos), game := {world := floor}}
  let angler := Workbench.replaceSlots s (Slots.blank.set! 0 (Crafting.Stack.of Fishing.rod 1)) {}
  let caught := Fishing.reel angler {pos := ⟨500,22000,500⟩,biteTicks := 1}
  let mut drops := caught.drops
  let mut trace := drops
  for _ in [:50] do
    drops := Drops.settle floor drops
    if let some item := drops[0]? then trace := trace.push item
  return trace

def flightTrace : Array ThrowMotion.Motion := Id.run do
  let floor := (List.range 12).foldl (fun w x => w.set ⟨x,19,0⟩ .stone) World.empty
  let mut m : ThrowMotion.Motion := ⟨0,21315,500,5200,5500,0⟩
  let mut trace := #[m]
  for _ in [:34] do
    m := ThrowMotion.step floor m
    trace := trace.push m
  return trace

private def flightMesh (v : Canvas) (out : ByteArray) (x y size : Float) (tick : Nat) : ByteArray := Id.run do
  let scale := size/5.5
  let xy := fun (m : ThrowMotion.Motion) =>
    (x-size*0.46+scale*m.x.toInt64.toFloat/1000,y-scale*(m.y-20000).toInt64.toFloat/1000)
  let mut out := rect v out (x-size*0.49) (y+1) (size*0.99) 1 (swatch 2)
  let i := min tick (flightTrace.size-1)
  for j in [:i] do
    let (xx,yy) := xy flightTrace[j]!
    out := rect v out xx yy 0.8 0.8 (swatch 15)
  let (xx,yy) := xy flightTrace[i]!
  let item := dropMesh ⟨0,0,0⟩ (tick*3) (some .wood) none
  return projectMesh v out item xx yy (size*0.56)

def preview (v : Canvas) (out : ByteArray) (subject : Subject) (x ground size : Float) (ms : Nat) : ByteArray :=
  let deg := (ms/32+26)%360
  let yaw : Int := deg
  let phase := ms/42
  match subject with
  | .clickStacks pack cursor grid => Id.run do
    let some uv := itemSpriteUV "default:stick" | return out
    let mut out := out
    let width := size*0.31
    for (count,i) in [pack,cursor,grid].zipIdx do
      let left := x + (i.toFloat-1.5)*width
      out := rect v out left (ground-1) (width-1) 1 (swatch 2)
      for j in [:count] do
        out := rect v out (left+width*0.08) (ground-width*0.80-j.toFloat*size*0.09)
          (width*0.78) (width*0.78) uv
    return out
  | .death kind age =>
    match FieldDomains.advance age (some (DeathPose.start kind {} 24)) with
    | none => out
    | some pose => projectMesh v out (deathMesh pose ⟨0,0,0⟩ 0 1) (x+size*0.1) ground (size*0.38)
  | .caughtFish tick => Id.run do
    let some d := catchTrace[tick]? | return out
    let some uv := itemSpriteUV Fishing.raw | return out
    let scale := size/7
    let px := x-size*0.42+(d.x-500).toInt64.toFloat*scale/1000
    let py := ground-(d.y-21000).toInt64.toFloat*scale/1000
    let out := rect v out (x-size*0.46) (ground+1) (size*0.91) 1 (swatch 2)
    return rect v out px (py-size*0.23) (size*0.23) (size*0.23) uv
  | .fishMeal progress ready => Id.run do
    let some uv := itemSpriteUV (if ready then Fishing.cooked else Fishing.raw) | return out
    let width := size*0.66
    let out := rect v out (x-width/2) (ground-width-3) width width uv
    let track := rect v out (x-width/2) ground width 2 (swatch 2)
    return rect v track (x-width/2) ground (width*(min Furnaces.cookTime progress).toFloat/Furnaces.cookTime.toFloat) 2 (swatch 15)
  | .harvest item count => Id.run do
    let some uv := itemSpriteUV item | return out
    let mut out := out
    let spacing := min (size*0.22) (size/(max 1 count).toFloat)
    for i in [:count] do
      let left := x + (i.toFloat-count.toFloat/2)*spacing
      let bob := ((ms.toFloat/230)+i.toFloat).sin * size*0.04
      out := rect v out left (ground-size*0.4+bob) spacing spacing uv
    return out
  | .flight tick => flightMesh v out x ground size tick
  | .grazing samples current winner => Id.run do
    let width := size*0.57
    let left := x-size*0.07
    let top := ground-width
    let point := fun (p : Pos) => (left+(p.x+6).toInt64.toFloat*width/13,top+(p.z+6).toInt64.toFloat*width/13)
    let dot := width/13
    let sheep := sheepMesh ⟨0,0,0⟩ 28 phase true
    let mut out := projectMesh v out sheep (x-size*0.31) ground (size*0.23)
    out := rect v out left top width width (swatch 4)
    for q in samples do
      let (xx,yy) := point q
      out := rect v out xx yy dot dot (swatch 2)
    let (wx,wy) := point winner
    out := rect v out (wx-dot*0.35) (wy-dot*0.35) (dot*1.7) (dot*1.7) (swatch 16)
    let (xx,yy) := point current
    return rect v out xx yy dot dot (swatch 15)
  | .detector first second _ lit => Id.run do
    let unit := size*0.22
    let mut buf := rect v out (x-2*unit) ground (4*unit) 2 (swatch 2)
    buf := rect v buf (x-unit/2) (ground-1) unit 3 (swatch (if lit then 7 else 8))
    let cart : Rails.Cart := {cell := ⟨0,0,0⟩,entry := .west,phase := 500}
    for center in [first,second] do
      if (center-500).natAbs < 1950 then
        let px := x+((center-500).toInt64.toFloat/1000-0.5)*unit
        buf := projectMesh v buf (RailMesh.cart {} cart ⟨0,0,0⟩) px ground unit
    return buf
  | .spawnerBatch births => Id.run do
    let angle := deg.toFloat*0.01745329252
    let mut out := projectMesh v out (blockMesh .skeletonSpawner angle) (x-size*0.3) ground (size*0.27)
    let skeleton := skeletonMesh ⟨0,0,0⟩ yaw phase
    for i in [:births] do
      let xx := x + (0.02+0.26*(i%2).toFloat)*size
      let yy := ground - (if i < 2 && births > 2 then size*0.32 else 0)
      out := projectMesh v out skeleton xx yy (size*0.2)
    return out
  | .boat =>
    let hull : Boats.Hull := {x := 0,y := 0,z := 0,yaw}
    projectMesh v out (BoatMesh.mesh hull ⟨0,0,0⟩) x ground (size*0.58)
  | .cart =>
    let c : Rails.Cart := {cell := ⟨0,0,0⟩,entry := .west,phase := (ms/2)%1000}
    projectMesh v out (RailMesh.cart {} c ⟨0,0,0⟩) (x-size*0.28) ground (size*0.55)
  | .text => out
  | .block .air =>

    let r := size*0.33
    [(-1,-1),(1,-1),(-1,1),(1,1)].foldl (fun buf (a,b) =>
      let xx := x+a*r
      let yy := ground-size*0.35+b*r
      let buf := rect v buf (min xx (xx-a*3)) yy 3 0.7 (swatch 2)
      rect v buf xx (min yy (yy-b*3)) 0.7 3 (swatch 2)) out
  | .block b => projectMesh v out (blockMesh b (deg.toFloat*0.01745329252)) x ground (size*0.68)
  | .skeleton => projectMesh v out (skeletonMesh ⟨0,0,0⟩ yaw phase) x ground (size*0.49)
  | .walker => projectMesh v out (creatureMesh ⟨0,0,0⟩ yaw phase false) x ground (size*0.49)
  | .pig => projectMesh v out (pigMesh ⟨0,0,0⟩ yaw phase) x ground (size*0.69)
  | .cow => projectMesh v out (cowMesh ⟨0,0,0⟩ yaw phase) x ground (size*0.52)

end Voxel.Native.FieldNotebook
