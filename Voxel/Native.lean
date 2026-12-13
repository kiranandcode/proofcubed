import Voxel.PortalMesh
import Voxel.PickupSound
import Voxel.FishingSound
import Voxel.Food
import Voxel.Instruments
import Voxel.TorchLight
import Voxel.CircuitMesh
import Voxel.Transport
import Voxel.RailMesh
import Voxel.CartSmoke
import Voxel.BoatMesh
import Voxel.Milestones
import Voxel.DeathScreen
import Voxel.InventoryPreview
import Voxel.Wield
import Voxel.NativeProofs
import Voxel.Simulation
import Voxel.DungeonWorld
import Voxel.Buckets
import Voxel.Ground
import Voxel.WorkbenchHUD
import Voxel.MiningInput
import Voxel.FieldNotebook
import Voxel.FieldInspector
import Voxel.TitleScreen
import Voxel.AchievementScreen
import Voxel.Storage
import Voxel.Clouds
import Voxel.Generated.Clock

namespace Voxel.Native
open Geometry

@[extern "voxel_gpu_open"] opaque openGPU (title : @& String) (atlas : @& ByteArray) (w h : UInt32) : IO Unit
@[extern "voxel_gpu_light"] opaque uploadLight (field : @& ByteArray) : IO Unit
@[extern "voxel_gpu_mesh"] opaque uploadBatch (mesh : @& ByteArray) (kind : UInt8) : IO Unit
@[extern "voxel_gpu_frame"] opaque drawFrame (matrix overlay sky light actors clouds wield hurtRanges : @& ByteArray) (characterVertices panelVertices : UInt32) (portalVertices : UInt32 := 0) : IO Unit

def hurtRange (ranges : ByteArray) (start stop : Nat) (visible : Bool) : ByteArray := Id.run do
  if !visible || start ≥ stop then return ranges
  let mut result := ranges
  for value in [start/24,(stop-start)/24] do
    for shift in [0,8,16,24] do result := result.push (value >>> shift).toUInt8
  return result

private def uploadMesh (mesh : ByteArray) (liquid : Bool) : IO Unit := uploadBatch mesh (if liquid then 1 else 0)
@[extern "voxel_gpu_poll"] opaque poll : IO UInt64
@[extern "voxel_gpu_size"] opaque screenSize : IO UInt64
@[extern "voxel_gpu_pointer"] opaque menuPointer : IO UInt64
@[extern "voxel_gpu_menu_event"] opaque nextMenuEvent : IO UInt64
@[extern "voxel_audio_pickup"] opaque playMono (pcm : @& ByteArray) (pitch gain : Float32) : IO Unit
@[extern "voxel_gpu_menu"] opaque menuMode (opened : Bool) : IO Unit
@[extern "voxel_gpu_close"] opaque closeGPU : IO Unit

private def heart (v : Canvas) (buf : ByteArray) (x y : Float) (units : Nat) : ByteArray := Id.run do
  let mut out := buf
  for row in [0:7] do
    let mask := (#[54,127,127,127,62,28,8][row]?).getD 0
    for col in [0:7] do
      if mask.testBit (6-col) then
        let filled := units ≥ 2 || (units == 1 && col < 4)
        let color := if !filled then 8 else if row == 1 && col == 1 then 9 else 7
        out := rect v out (x+col.toFloat) (y+row.toFloat) 1 1 (swatch color)
  return out

private def breath (v : Canvas) (buf : ByteArray) (x y : Float) (airTicks : Nat) : ByteArray := Id.run do
  let mut out := buf
  for i in [:10] do
    let left := x+8*i.toFloat
    let filled := (9-i)*75 < airTicks
    let edge := swatch (if filled then 13 else 2)
    out := rect v out (left+2) y 3 1 edge
    out := rect v out left (y+2) 1 3 edge
    out := rect v out (left+6) (y+2) 1 3 edge
    out := rect v out (left+2) (y+6) 3 1 edge
    for (dx,dy) in [(1,1),(5,1),(1,5),(5,5)] do
      out := rect v out (left+dx) (y+dy) 1 1 edge
    if filled then
      out := rect v out (left+2) (y+1) 3 5 (swatch 15)
      out := rect v out (left+2) (y+2) 2 1 (swatch 14)
  return out

private def hud (v : Canvas) (s : Session)
    (captured inventory : Bool) (cameraMode : Nat) (modName notice : String) : ByteArray := Id.run do
  if inventory && s.health > 0 then
    let mut panel := WorkbenchHUD.draw s v.w
    if s.openCart.isNone && s.openChest.isNone && s.openFurnace.isNone then
      panel := label v panel 8 (v.h-10) ("MOD  " ++ (modName.take 26).toString)
    return label v panel (v.w-67) (v.h-10) "V FIELD NOTES" 0.76
  let mut out := ByteArray.emptyWithCapacity 65000
  let held := Workbench.hotbarStack s
  let c := v.w/2; let h := v.h/2
  if cameraMode != 2 then
    out := rect v out (c-4) (h-0.75) 8 1.5 (swatch 5)
    out := rect v out (c-0.75) (h-4) 1.5 8 (swatch 5)
    out := rect v out (c-3.5) (h-0.4) 7 0.8 (swatch 0)
    out := rect v out (c-0.4) (h-3.5) 0.8 7 (swatch 0)
  let start := c-103.5
  out := rect v out (start-1) (v.h-27) 208 23 (swatch 5)
  let layout := Workbench.layout s
  let stacks := layout.slots
  for i in [:9] do
    let x := start+23*i.toFloat
    out := rect v out x (v.h-26) 22 21 (swatch (if i == layout.hotbar then 6 else 2))
    out := rect v out (x+1.3) (v.h-24.7) 19.4 18.4 (swatch 1)
    let stack := stacks[i]?.getD {}
    out := WorkbenchHUD.stackIcon v out (x+11) (v.h-23.5) stack
    if stack.count > 1 then
      let n := toString stack.count
      out := label v out (x+20-n.length.toFloat*4) (v.h-12) n 0.72
  for i in [0:10] do out := heart v out (start+8*i.toFloat) (v.h-37) (s.health-2*i)
  let protection := Armour.protection s.armour
  if protection > 0 then
    for i in [:10] do
      let x := c+96-8*i.toFloat
      for (mask,row) in [54,127,127,62,62,62,62].zipIdx do
        for col in [:7] do
          if mask.testBit (6-col) then
            let full := 2*i+1 < protection || (2*i < protection && col ≥ 3)
            out := rect v out (x+col.toFloat) (v.h-37+row.toFloat) 1 1 (swatch (if full then 12 else 2))
  if s.airTicks < 750 then out := breath v out (c+23) (v.h-47) s.airTicks
  let item := if held.count == 0 then "Hand" else WorkbenchHUD.itemName held
  if protection == 0 then out := label v out (c+103-item.length.toFloat*4.8) (v.h-35) item
  out := rect v out (v.w-36) 5 31 12 (swatch 1)
  out := label v out (v.w-33) 8 (Daylight.clockText s.worldTime)
  if !captured && !inventory && s.health > 0 then
    out := rect v out (c-102) 5 204 13 (swatch 1)
    out := label v out (c-98) 8 "CLICK TO LOOK   I INVENTORY   V FIELD NOTES" 0.76
  if !notice.isEmpty && !inventory then
    let txt := (notice.take ((v.w/5-4).toUInt32.toNat)).toString
    let y := if s.airTicks < 750 then v.h-63 else v.h-54
    out := rect v out 5 y (min (v.w-10) (8+txt.length.toFloat*4.8)) 12 (swatch 1)
    out := label v out 9 (y+3) txt
  return out

private def flag (info : UInt64) (n : Nat) : Bool := info.toNat.testBit n
private def delta (info : UInt64) (shift : Nat) : Int :=
  let n : Int := (info.toNat >>> shift) % 65536
  if n ≥ 32768 then n-65536 else n

private def millis : IO Nat := do return (← VoxelClock.ticksNS).toNat / 1000000

private def axis (positive negative : Bool) : Int :=
  (if positive then 1 else 0) - (if negative then 1 else 0)

def cursorXY (w : Float) (event : UInt64) : Float × Float :=
  ((event.toNat%65536).toFloat/65535*w, ((event.toNat >>> 16)%65536).toFloat/65535*240)

private def benchKeys (s : Session) (bits : UInt64) : Session := Id.run do
  let dx := axis (flag bits 25) (flag bits 24)
  let dy := axis (flag bits 27) (flag bits 26)
  let mut out := Workbench.cursorBy s dx dy
  if flag bits 19 then out := Workbench.nextIngredient out
  if flag bits 13 then out := Workbench.reserve out
  if flag bits 28 then out := Workbench.refund out
  if flag bits 29 then out := Workbench.take out
  return out

private def cameraEye (b : Physics.Body) (anchor : Pos) : Vec3 :=
  let (x,y,z) := b.eye
  ⟨(x-1000*anchor.x).toInt64.toFloat/1000,(y-1000*anchor.y).toInt64.toFloat/1000,
   (z-1000*anchor.z).toInt64.toFloat/1000⟩

private def aim (s : Session) (yaw pitch : Int) : Option (Pos × Pos) :=
  crosshairFrom s.game.world (Survival.body s).eye yaw pitch

structure Graphics where
  models : Std.HashMap Nat SpriteModel
  badgeRow : Nat
  pickup : ByteArray
  rodCast : ByteArray
  splash : ByteArray

def openGame (player pig cow spider sheep fleece : ByteArray) : IO Graphics := do
  let scene := textureAtlas player pig ++ ArmourArt.sheet ++ cowAtlas cow spider sheep fleece
  let row := scene.size/(256*4)
  if row+32 != bandRow then throw (IO.userError s!"Atlas band expected at row {bandRow}, found {row+32}")
  let sheet := scene ++ badgeSheet ++ blockBand ++ AchievementScreen.sheet
  openGPU TitleScreen.gameTitle sheet 256 (sheet.size/(256*4)).toUInt32
  return ⟨spriteModels sheet, row, PickupSound.sample, FishingSound.castSample, FishingSound.splashSample⟩

private def playBite (graphics : Graphics) (pitch : Float32) (pos : Pos) (player : Physics.Body) : IO Unit := do
  let (x,y,z) := player.eye
  let distance := ((pos.x-x)^2+(pos.y-y)^2+(pos.z-z)^2).toInt64.toFloat.sqrt/1000
  let gain := 0.25 * max 0 (1-distance/16)

  if gain > 0 then playMono graphics.splash (pitch/4) gain.toFloat32

inductive Exit where | quit | title deriving BEq

private inductive PauseExit where | resume | title | quit deriving BEq

def canvas : IO Canvas := do
  let size ← screenSize
  return ⟨(240 : Float)*(max 1 size.toUInt32.toNat).toFloat/(max 1 (size >>> 32).toUInt32.toNat).toFloat,240⟩

private def readNotebook (session : Session) (first : FieldNotes.Topic) (origin : String) (render : ByteArray → IO Unit) : IO Bool := do
  menuMode true
  let mut topic := first
  let mut formal := false
  let mut offset := 0
  let mut cachedWidth : Float := 0
  let mut cachedTopic : Option FieldNotes.Topic := none
  let mut lines : Array String := #[]
  let mut lastView : Option (Bool × Nat) := none
  let mut lastOffset := 0
  let mut mesh := ByteArray.empty
  let mut lastToken : Option (Nat × Nat) := none
  let mut pageStart ← IO.monoMsNow
  let mut hoverStart := 0
  let mut lastAnim := 0
  let mut hoveredSpan : Option TheoremText.Span := none
  repeat
    let keys ← poll
    let pointer ← menuPointer
    if flag keys 0 then return false
    if flag keys 23 || flag pointer 43 then return true
    let v ← canvas
    let mut action : Option FieldNotebook.Button := none
    if flag keys 24 then action := some .previous
    if flag keys 25 then action := some .next
    if flag keys 19 then action := some .toggle
    if flag keys 26 then action := some .up
    if flag keys 27 then action := some .down
    repeat
      let e ← nextMenuEvent
      if e == 0 then break
      match (e.toNat >>> 32)%256 with
      | 1 =>
        let (x,y) := cursorXY v.w e
        action := FieldNotebook.hit v x y
      | 16 => action := some .blocks
      | 17 => action := some .poses
      | 18 => action := some .throws
      | _ => pure ()
    let wheel := (pointer.toNat >>> 48)%256
    let mut scroll : Int := if wheel ≥ 128 then 256-(wheel : Int) else -(wheel : Int)
    match action with
    | some .close => return true
    | some .previous | some .next =>
      topic := FieldNotes.adjacent topic (if action == some .next then 1 else -1)
      offset := 0
    | some .blocks | some .poses | some .throws =>
      topic := if action == some .blocks then .blocks else if action == some .poses then .creatures else .throwing
      formal := false
      offset := 0
    | some .toggle => formal := !formal; offset := 0
    | some .up => scroll := -1
    | some .down => scroll := 1
    | none => pure ()
    let page := FieldNotes.page topic
    let now ← IO.monoMsNow
    if cachedTopic != some topic then pageStart := now
    let pageElapsed := now-pageStart
    let illustration := if formal then none else FieldInspector.illustration topic pageElapsed
    if cachedTopic != some topic || cachedWidth != v.w then
      lines := FieldNotebook.wrapSignature v page.statement.text
      cachedTopic := some topic
      cachedWidth := v.w
      lastView := none
    let scope := if topic == first then origin else "Field observations"
    if lastView.map Prod.fst != some formal then
      lastOffset := FieldNotebook.maxOffset v scope page.summary page.statement.name lines formal illustration.isSome
    offset := min lastOffset (((offset : Int)+scroll).toNat)
    let (mx,my) := cursorXY v.w pointer
    let hit := if formal then FieldNotebook.tokenAt v lines offset mx my else none
    let token := hit.map (fun t => (t.line,t.start))
    if token != lastToken || lastView != some (formal,offset) then
      hoverStart := now
      hoveredSpan := hit.bind fun t => FieldInspector.spanAt page.statement
        (FieldNotebook.sourceOffset page.statement.text v t)
    let elapsed := now-hoverStart
    let animation := if hoveredSpan.isSome then elapsed/100 else if illustration.isSome then pageElapsed/100 else 0
    if lastView != some (formal,offset) || token != lastToken || lastAnim != animation then
      let inspector := hoveredSpan.map (fun h => FieldInspector.inspect h session elapsed (some topic))
      mesh := FieldNotebook.drawInteractive v page.title scope page.summary page.statement.name lines offset formal
        hit inspector (if formal then elapsed else pageElapsed) illustration
      lastView := some (formal,offset)
      lastToken := token
      lastAnim := animation
    render mesh
  return false

private def achievements (earned : List String) (render : ByteArray → IO Unit) : IO PauseExit := do
  let mut drag : AchievementMap.Drag := {}
  let mut lastTick ← millis
  let mut held := false
  repeat
    let bits ← poll
    if flag bits 0 then return .quit
    if flag bits 23 || flag bits 20 then return .resume
    let now ← millis
    for _ in [:min 10 ((now-lastTick)/50)] do drag := AchievementMap.tick drag
    let remainder := (now-lastTick)%50
    lastTick := now-remainder
    let size ← screenSize
    let w := max 1 size.toUInt32.toNat
    let h := max 1 (size >>> 32).toUInt32.toNat
    let scale := max 1 (min (w/320) (h/240))
    let v : Canvas := ⟨((w+scale-1)/scale).toFloat,((h+scale-1)/scale).toFloat⟩
    let xy := fun (e : UInt64) =>
      let (x,y) := cursorXY v.w e
      (x.floor,(y*v.h/240).floor)
    let (ox,oy) := AchievementScreen.origin v
    let move := fun (d : AchievementMap.Drag) (x y : Float) =>
      AchievementMap.move d true (x-ox).toInt64.toInt (y-oy).toInt64.toInt
    repeat
      let event ← nextMenuEvent
      if event == 0 then break
      let (x,y) := xy event
      match (event.toNat >>> 32)%256 with
      | 1 =>
        if AchievementScreen.doneHit v x y then return .resume
        held := true
        drag := move drag x y
      | 3 =>
        if held then drag := move drag x y
        held := false
        drag := {drag with last := none}
      | _ => pure ()
    let (x,y) := xy (← menuPointer)
    if held then drag := move drag x y
    render (AchievementScreen.draw v earned (drag.scroll (remainder.toFloat/50)) x y now)
  return .quit

private def pause (earned : List String) (render : ByteArray → IO Unit) (save : IO Unit) : IO PauseExit := do
  menuMode true
  let mut saveFailed := false
  repeat
    let bits ← poll
    if flag bits 23 then return .resume
    let v ← canvas
    let (x,y) := cursorXY v.w (← menuPointer)
    let mut leaving := if flag bits 0 then some PauseExit.quit else none
    repeat
      let event ← nextMenuEvent
      if event == 0 then break
      if (event.toNat >>> 32)%256 == 1 then
        let (mx,my) := cursorXY v.w event
        match TitleScreen.pauseHit v mx my with
        | some .resume => return .resume
        | some .saveToTitle => leaving := some .title
        | some .achievements =>
          match ← achievements earned render with
          | .resume => return .resume
          | _ => leaving := some .quit
        | none => pure ()
    if let some exit := leaving then
      try
        save
        return exit
      catch e =>
        IO.eprintln s!"Could not save world: {e}"
        saveFailed := true
    let panel := TitleScreen.drawPaused v x y
    render (if saveFailed then label v panel (v.w/2-74) 164 "Save failed. Try again." else panel)
  return .quit

def run (initial : Session) (graphics : Graphics) (mods : Array GameMod)
    (save : Option System.FilePath) (frames : Option Nat) : IO Exit := do
  let mut s := DungeonWorld.nearPlayer {initial with crafting := Workbench.layout initial}
  if (s.openBench.isSome && !s.atBench) || !Workbench.fitsGrid s then
    s := Survival.closeInventory s
  let mut yaw := s.yaw.toInt64.toFloat
  let mut pitch := s.pitch.toInt64.toFloat
  let mut cameraMode := 0
  let mut cloudSection : Option (Int × Int) := none
  let mut cloudSteps := 0
  let mut lastWalk := 0
  let mut waterViewer := (Survival.body s).cell
  let mut anchor := sceneAnchor waterViewer
  let mut fishingSplashStart : Option (Nat × Pos × Nat) := none
  let mut smoke : Array CartSmoke.Puff := #[]
  let mut smokeTick := 0
  let mut swingStart : Option Nat := none
  let mut nextPunch := 0
  let mut dragSource : Option Nat := none
  let mut activeBadge : Option Milestones.Badge := none
  let mut badgeEnd := 0
  let mut noticeEnd := 0
  let mut notice := ""
  let mut modIndex := 0
  let mut inventory := s.health > 0 && (s.crafting.held.count > 0 || s.crafting.cells.any (fun v => v.count > 0) || s.openCart.isSome || s.openBench.isSome || s.openChest.isSome || s.openFurnace.isSome)
  let mut deathFocus := DeathScreen.Choice.respawn
  let mut lastDeathPointer : Option UInt32 := none
  let mut saveFailed := false
  let mut dirty := s.dungeonChunks.map (·.order.size) != initial.dungeonChunks.map (·.order.size)
  let mut clockDirty := false
  let mut count := 0
  let mut lastSave := 0
  let mut accumulator := 0
  let mut jumpPending := false
  let mut dig : MiningInput.Clock := {}
  let sprite := fun (name : String) => (ItemArt.spriteIndex name).bind (fun i => graphics.models[i]?)
  let mut equip : Wield.Equip := {}
  let mut equipTick := 0
  let mut wieldItem : Option (String × Option Nat) := none
  let mut previewKey : Option (UInt32 × String × Array Crafting.Stack) := none
  let mut exit := Exit.quit
  do
    menuMode (inventory || s.health == 0)
    let mesh := sceneMesh s.game.world anchor s.farmland ++ TallGrass.mesh s anchor ++ RailMesh.track s.rails anchor s.circuit ++ CircuitMesh.mesh s.circuit anchor ++ TorchLight.mesh s.torches anchor
    let mut lightField := TorchLight.volume s.game.world anchor s.torches
    uploadLight lightField
    uploadMesh mesh false
    uploadMesh (waterMesh s.game.world anchor waterViewer) true
    if frames.isSome then IO.println s!"Uploaded {mesh.size/72} world triangles"
    let mut prior ← millis
    let mut deathStart := prior
    repeat
      if let some stop := frames then if count ≥ stop then break
      let bits ← poll
      if flag bits 0 && s.health > 0 then
        dirty := true
        break
      let now ← millis
      let elapsed := min 200 (now-prior)
      prior := now
      let before := s
      let pointer ← menuPointer
      if s.health > 0 && flag pointer 41 then cameraMode := (cameraMode+1)%3
      let mut acted := false
      let size ← screenSize
      let width := max 1 size.toUInt32.toNat; let height := max 1 (size >>> 32).toUInt32.toNat
      let aspect := width.toFloat/height.toFloat
      let oldMenu := inventory
      if s.health == 0 then inventory := false
      else if flag bits 20 || (inventory && flag bits 23) then inventory := !inventory
      if oldMenu != inventory then
        if inventory then s := {s with earned := Milestones.record s.earned .openInventory}
        if oldMenu && !inventory && s.health > 0 then
          s := Survival.closeInventory s
          acted := true
        menuMode inventory
        dragSource := none
        dig := {}
        jumpPending := false
      if !inventory && s.health > 0 then
        let dt := elapsed.toFloat/1000
        yaw := yaw + (delta bits 32).toInt64.toFloat*0.17 + (axis (flag bits 15) (flag bits 14)).toInt64.toFloat*100*dt
        pitch := pitch - (delta bits 48).toInt64.toFloat*0.17 + (axis (flag bits 16) (flag bits 17)).toInt64.toFloat*90*dt
        if yaw < 0 || yaw ≥ 360 then yaw := yaw-(yaw/360).floor*360
        pitch := max (-85) (min 85 pitch)
      let yi := yaw.round.toInt64.toInt%360
      let pi := pitch.round.toInt64.toInt
      if s.yaw != yi || s.pitch != pi then
        s := NativeInput.apply s (.play "view" yi pi)
        dirty := true
      let active := !inventory && s.health > 0
      jumpPending := jumpPending || (active && flag bits 13)
      accumulator := accumulator + elapsed
      while accumulator ≥ Physics.tickMillis do
        accumulator := accumulator - Physics.tickMillis
        cloudSteps := cloudSteps+1
        if s.health > 0 then
          let input : Physics.Input := if inventory then {yaw := yi} else
            {forward := axis (flag bits 1) (flag bits 2), strafe := axis (flag bits 4) (flag bits 3),
             yaw := yi, jump := jumpPending || flag bits 5, sneak := flag pointer 42}
          let priorHook := s.hook
          let priorNether := s.game.world.generator.isNether
          s := DungeonWorld.nearPlayer (Simulation.tick s input)

          if priorNether != s.game.world.generator.isNether then smoke := #[]
          else if RailPower.pulse s.worldTime then
            let (ex,ey,ez) := (Survival.body s).eye
            let eye := (ex.toInt64.toFloat/1000,ey.toInt64.toFloat/1000,ez.toInt64.toFloat/1000)
            let world := s.game.world
            let solid := fun (x y z : Int) => !(world.get ⟨x,y,z⟩).passable
            smoke := (smoke ++ CartSmoke.emitted s.cartExhaust eye).filterMap (CartSmoke.step solid)
            smokeTick := now
          if Fishing.biteStarted priorHook s.hook then
            if let some hook := s.hook then
              fishingSplashStart := some (now,hook.pos,hook.rng)
              playBite graphics (priorHook.map Fishing.splashPitch |>.getD 1) hook.pos (Survival.body s)
        else if !s.drops.isEmpty then
          s := {s with drops := Drops.settle s.game.world s.drops}
        jumpPending := false
      if inventory && s.health > 0 && ((before.openCart.isSome && s.openCart.isNone) || s.openCart.any (fun i => !s.cartInRange i) || (s.openBench.isSome && !s.atBench) || (before.openChest.isSome && s.openChest.isNone) ||
          s.openChest.any (fun p => !s.storageInRange p) || (before.openFurnace.isSome && s.openFurnace.isNone) ||
          s.openFurnace.any (fun p => !s.canUseFurnace p)) then
        s := Survival.closeInventory s
        inventory := false
        menuMode false
        dragSource := none
        acted := true
      let hotbar := (pointer.toNat >>> 32)%16
      let wheel := (pointer.toNat >>> 48)%256
      if s.health > 0 && hotbar > 0 && hotbar ≤ 9 then
        s := Workbench.selectHotbar s (hotbar-1)
        acted := true
      else if active && s.health > 0 && wheel != 0 then
        let amount : Int := if wheel ≥ 128 then (wheel : Int)-256 else wheel
        s := Workbench.selectHotbar s ((((Workbench.layout s).hotbar : Int)-amount)%9).toNat
        acted := true
      if s.health == 0 then
        dig := {}
        let entered := before.health > 0
        if entered then
          inventory := false
          dragSource := none
          swingStart := none
          deathFocus := .respawn
          deathStart := now
          saveFailed := false
          lastDeathPointer := none
          menuMode true
        let canvas : Canvas := ⟨240*aspect,240⟩
        let (mx,my) := cursorXY canvas.w pointer
        if lastDeathPointer != some pointer.toUInt32 then
          if let some target := DeathScreen.hit canvas mx my then deathFocus := target
        lastDeathPointer := some pointer.toUInt32
        if !entered && (flag bits 19 || flag bits 26 || flag bits 27) then deathFocus := deathFocus.next
        let mut choice : Option DeathScreen.Choice := none
        if !entered && flag bits 29 then choice := some deathFocus
        if !entered && flag bits 31 then choice := some .respawn
        repeat
          let event ← nextMenuEvent
          if event == 0 then break
          if (event.toNat >>> 32)%256 == 1 && choice.isNone then
            let (x,y) := cursorXY canvas.w event
            choice := DeathScreen.hit canvas x y
        if flag bits 0 then choice := some .saveQuit
        if choice == some .saveQuit then
          try
            if let some path := save then persistSession s path
            dirty := false
            clockDirty := false
            exit := if flag bits 0 then .quit else .title
            break
          catch e =>
            IO.eprintln s!"Could not save world: {e}"
            saveFailed := true
        if choice == some .respawn then
          s := Survival.respawn (Portals.homeForRespawn s)
          acted := true
          saveFailed := false
          menuMode false
          yaw := s.yaw.toInt64.toFloat
          pitch := s.pitch.toInt64.toFloat
      else if inventory then
        if s.openCart.isNone && s.openChest.isNone && s.openFurnace.isNone && [13,19,24,25,26,27,28,29].any (flag bits) then
          s := benchKeys s bits
          acted := true
        repeat
          let event ← nextMenuEvent
          if event == 0 then break
          let (x,y) := cursorXY (240*aspect) event
          let kind := (event.toNat >>> 32)%256
          if 16 ≤ kind && kind < 25 then
            s := WorkbenchHUD.hotbarKey s (240*aspect) x y (kind-16)
          else
            let (changed,source) := WorkbenchHUD.pointer s (240*aspect) x y kind dragSource (flag event 40)
            s := changed
            dragSource := source
          acted := true
      else
        let clicking := flag bits 21 || flag pointer 37
        let hitActor := if clicking then Transport.target s yi pi true else none
        if clicking && now ≥ nextPunch then
          swingStart := some now
          nextPunch := now + (if hitActor.isSome || (aim s yi pi).isSome then 250 else 500)
          if let some hit := hitActor then
            match hit with
            | .boat _ | .cart _ | .resident _ | .creature | .skeleton | .pig | .cow | .spider | .sheep =>
              s := Transport.punch s hit yi pi
              acted := true
            | .rail _ | .torch _ => pure ()
        let (afterMining,progress,removed) := MiningInput.frame s dig yi pi (flag pointer 37) (flag bits 21) elapsed
        s := afterMining
        dig := progress
        acted := acted || removed
        if flag bits 6 then
          dig := {}
          let building := (Workbench.blockFor (Workbench.hotbarStack s).name).isSome
          let surface := if building then Placement.surface s yi pi else aim s yi pi
          let station := surface.bind fun (p,_) =>
            if flag pointer 40 && s.game.world.get p == .furnace then none else Survival.useStation s p
          if let some next := Transport.useAim s yi pi then
            s := next
            if s.openCart.isSome then
              inventory := true
              menuMode true
              dragSource := none
              jumpPending := false
          else if let some next := station then
            s := next
            if s.openCart.isSome || s.openBench.isSome || s.openChest.isSome || s.openFurnace.isSome then
              inventory := true
              menuMode true
              dragSource := none
              jumpPending := false
          else if (Workbench.hotbarStack s).name == Fishing.rod then
            let next := Fishing.use s yi pi
            if s.hook.isNone && next.hook.isSome then
              playMono graphics.rodCast (FishingSound.castPitch (← IO.rand 0 16777215)) 0.5
            s := next
            swingStart := some now
          else if (Workbench.hotbarStack s).name == Ranged.bow then s := Ranged.shoot s yi pi
          else if let some fed := Food.useHand s then s := fed
          else if let some read := Instruments.use s then s := read
          else if Buckets.selected s then s := Buckets.useAim s yi pi
          else if let some (hit,air) := surface then
            let below := {hit with y := hit.y-1}
            if (Workbench.hotbarStack s).name == "overworld:flint_and_steel" then s := Portals.ignite s hit air
            else if building && !flag pointer 40 && (s.circuit.at? below).any (fun part => match part with | .lever _ => true | _ => false) then
              s := CircuitItems.toggle s below
            else if CircuitItems.top hit == air && (s.circuit.at? hit).any (fun p => match p with | .lever _ => true | _ => false) then
              s := CircuitItems.toggle s hit
            else if TorchItems.selected s then s := TorchItems.place s hit air
            else if (Redstone.itemPart (Workbench.hotbarStack s).name).isSome then
              if CircuitItems.top hit == air then s := CircuitItems.install s hit
              else s := {s with message := "Aim at an exposed top face."}
            else if let some planted := Saplings.useAt s hit air then s := planted
            else if let some planted := (if air == Crops.above hit then Crops.useAt s hit else none) then s := planted
            else if Tools.isHoe (Workbench.hotbarStack s).name then s := Farming.useAim s yi pi
            else s := Survival.place s (if (s.game.world.get hit).isSnow then hit else air)
          else s := {s with message := "No block within reach."}
          swingStart := some now
          acted := true
        if flag bits 7 || flag bits 8 then
          s := NativeInput.apply s (.play (if flag bits 8 then "pair" else "craft") yi pi)
          acted := true
        if flag bits 12 then
          s := Survival.repel s
          swingStart := some now
          acted := true
        if flag pointer 38 then
          s := Survival.toss s (flag pointer 39)
          acted := true
        if flag bits 30 then
          s := (Crops.eat s).getD (Survival.eat s)
          acted := true
        if flag bits 19 && !mods.isEmpty then
          modIndex := (modIndex+1)%mods.size
          notice := "Mod  " ++ ((mods[modIndex]?).map (·.title)).getD ""
          noticeEnd := now+1800
        if flag bits 18 then
          if let some recipe := mods[modIndex]? then
            s := NativeInput.apply s (.mod recipe)
            acted := true
      if s.pickups > before.pickups then
        let a ← IO.rand 0 16777215
        let b ← IO.rand 0 16777215
        playMono graphics.pickup (PickupSound.pitch a b) PickupSound.gain
        dirty := true
      if before.earned != s.earned then
        activeBadge := s.earned.getLast?.bind Milestones.lookup
        badgeEnd := now+3000
        dirty := true
      if acted || oldMenu != inventory || before.health != s.health || s.pickups != before.pickups then
        dirty := true
        if !s.message.isEmpty && s.message != before.message then
          notice := s.message
          noticeEnd := now+1800
      if now ≥ badgeEnd then activeBadge := none
      if s.airTicks == Breath.capacity && notice == "Drowning! Swim up for air." then notice := ""
      let b := Survival.body s
      if before.cages != s.cages || before.residents != s.residents || before.spider != s.spider || before.ranged.skeleton != s.ranged.skeleton || before.ranged.arrows != s.ranged.arrows then dirty := true
      if before.liquidEditRevision != s.liquidEditRevision then dirty := true
      if before.saplings != s.saplings || before.farmland != s.farmland || before.crops != s.crops || before.carts != s.carts || before.ridingCart != s.ridingCart || before.railRevision != s.railRevision || before.boats != s.boats || before.ridingBoat != s.ridingBoat || Survival.body before != b || before.airTicks != s.airTicks || before.waterRevision != s.waterRevision || before.furnaces != s.furnaces then dirty := true
      if (s.health == 0 && before.drops != s.drops) || before.armour != s.armour || before.armourCarry != s.armourCarry then dirty := true
      if before.worldTime != s.worldTime then clockDirty := true
      if before.dungeonAnchor != s.dungeonAnchor || before.portals != s.portals || before.portalLocked != s.portalLocked then dirty := true
      let circuitChanged := before.circuit.visibleParts != s.circuit.visibleParts
      if circuitChanged then dirty := true
      let torchesChanged := before.torches != s.torches
      let terrainChanged := before.game.mined != s.game.mined || before.game.placed != s.game.placed || before.groundRevision != s.groundRevision
      let rebuilt := torchesChanged || circuitChanged || terrainChanged
      if rebuilt then dirty := true
      let nextAnchor := sceneAnchor b.cell
      let remesh := rebuilt || nextAnchor != anchor || before.railRevision != s.railRevision
      if torchesChanged || terrainChanged || nextAnchor != anchor then
        lightField := TorchLight.volume s.game.world nextAnchor s.torches
        uploadLight lightField
      if remesh then
        anchor := nextAnchor
        uploadMesh (sceneMesh s.game.world anchor s.farmland ++ TallGrass.mesh s anchor ++ RailMesh.track s.rails anchor s.circuit ++ CircuitMesh.mesh s.circuit anchor ++ TorchLight.mesh s.torches anchor) false
      if remesh || before.waterRevision != s.waterRevision || waterViewer != b.cell then
        waterViewer := b.cell
        uploadMesh (waterMesh s.game.world anchor waterViewer) true
      if !saveFailed && ((dirty && (acted || now ≥ lastSave+700)) || (clockDirty && now ≥ lastSave+60000)) then
        try
          if let some path := save then persistSession s path
          lastSave := now
          dirty := false
          clockDirty := false
        catch e =>
          if s.health > 0 then throw e
          IO.eprintln s!"Could not save world: {e}"
          saveFailed := true
      let (roll,focal) := if s.health == 0 then DeathScreen.camera (now-deathStart)
        else (s.hurtCamera.roll accumulator, Geometry.defaultFocal)
      let hurtHeading := if s.health == 0 then 0 else s.hurtCamera.heading
      let eye := cameraEye b anchor
      let view := Avatar.camera s.game.world anchor eye yaw pitch cameraMode
      let matrix := mvp view.eye view.yaw view.pitch aspect roll focal hurtHeading
      let v : Canvas := ⟨240*aspect,240⟩
      let phase := swingStart.elim 0.0 (fun begun => min 1 ((now-begun).toFloat/400))
      let swing := (3.14159265*phase.sqrt).sin
      let (mouseX,mouseY) := cursorXY v.w pointer
      let wet := if cameraMode == 0 then Physics.eyeInWater s.game.world b else
        Physics.waterAt s.game.world (1000*anchor.x+(1000*view.eye.x).floor.toInt64.toInt)
          (1000*anchor.y+(1000*view.eye.y).floor.toInt64.toInt) (1000*anchor.z+(1000*view.eye.z).floor.toInt64.toInt)
      let nether := s.game.world.generator.isNether
      let eyeCell : Pos := ⟨anchor.x+view.eye.x.floor.toInt64.toInt,
        anchor.y+view.eye.y.floor.toInt64.toInt, anchor.z+view.eye.z.floor.toInt64.toInt⟩
      let inLava := (s.game.world.get eyeCell).isLava
      let (sky,torch) := TorchLight.sample lightField anchor b.eye
      let mut wieldFrame := ByteArray.empty
      let stack := Workbench.hotbarStack s
      let selected := if stack.count == 0 then "" else stack.name
      if equipTick == 0 then equipTick := now
      let ticks := (now-equipTick)/50
      for _ in [:min 7 ticks] do equip := equip.tick selected
      equipTick := equipTick+50*ticks
      let cast := s.hook.isSome && selected == Fishing.rod
      let avatarItem := if cast then "default:stick" else selected
      let equipHeight := equip.previous+(equip.level-equip.previous)*(now-equipTick).toFloat/50
      let preview := inventory && s.health > 0 && s.openCart.isNone && s.openChest.isNone && s.openFurnace.isNone && Workbench.gridWidth s == 2
      if preview then
        let key := (pointer.toUInt32, avatarItem, s.armour)
        if previewKey != some key then
          uploadBatch (InventoryPreview.mesh v.w mouseX mouseY (Workbench.blockFor selected) (sprite avatarItem) s.armour) 3
          previewKey := some key
          wieldItem := none
        wieldFrame := InventoryPreview.frame v mouseY
      else if cameraMode == 0 && !inventory && s.health > 0 then
        previewKey := none
        let block := Workbench.blockFor equip.item
        let index := ItemArt.heldIndex equip.item cast
        let model := index.bind (fun i => graphics.models[i]?)
        if wieldItem != some (equip.item,index) then
          uploadBatch (Wield.mesh block model) 3
          wieldItem := some (equip.item,index)
        let exposure := (if wet then 0.72 else 1)*Daylight.exposure s.worldTime sky torch
        let kind := if block.isSome then Wield.Kind.block else if model.isSome then .sprite else .arm
        wieldFrame := Wield.frame aspect phase exposure kind equipHeight view.yaw view.pitch (equip.item == Fishing.rod)
      let mut overlay := if s.health == 0 then DeathScreen.draw v deathFocus saveFailed else hud v s (flag pointer 36) inventory cameraMode
        (((mods[modIndex]?).map (·.title)).getD "") (if noticeEnd > now then notice else "")
      let panelVertices := if preview then (overlay.size/24).toUInt32 else 0
      if inventory && s.health > 0 then
        overlay := overlay ++ WorkbenchHUD.drawHeld s v.w mouseX mouseY
      if let some badge := activeBadge.filter (fun _ => s.health > 0) then
        let x := v.w-160
        let y := (Milestones.popupY (now+3000-badgeEnd)).toInt64.toFloat
        overlay := rect v overlay x y 160 32 (region 0 graphics.badgeRow 160 32)
        if badge.icon == "badge:book" || badge.icon == "badge:bone" then
          overlay := rect v overlay (x+8) (y+8) 16 16 (region (if badge.icon == "badge:book" then 160 else 176) graphics.badgeRow 16 16)
        else overlay := WorkbenchHUD.stackIcon v overlay (x+16) (y+8) (Crafting.Stack.of badge.icon 1)
        let mut left := x+30
        for ch in badge.title.toList do
          overlay := rect v overlay left (y+18) 5 7 (glyphUV ch)
          left := left + (badgeAdvance ch).toFloat
      let belowGround := eyeCell.y < s.game.world.surfaceHeight eyeCell.x eyeCell.z - 2
      let caveSky := belowGround && sky < 0.85
      let daylight := if nether then Daylight.nether
        else if caveSky then Daylight.cave (Daylight.sample s.worldTime) sky
        else Daylight.sample s.worldTime
      let skyCamera := mvp ⟨0,0,0⟩ view.yaw view.pitch aspect roll focal hurtHeading

      let characterLight := fun (x y z height : Int) =>
        let (sky,torch) := TorchLight.sample lightField anchor (x,y+66*height/100,z)
        Daylight.exposure s.worldTime sky torch
      let mut actors := match s.creatures.mob with
        | none => ByteArray.empty
        | some mob =>
          let feet : Vec3 := ⟨(mob.body.x-1000*anchor.x).toInt64.toFloat/1000,
            (mob.body.y-1000*anchor.y).toInt64.toFloat/1000,(mob.body.z-1000*anchor.z).toInt64.toFloat/1000⟩
          creatureMesh feet mob.yaw s.worldTime (mob.fleeTicks > 0) 0 (characterLight mob.body.x mob.body.y mob.body.z Physics.height)
      let mut hurtRanges := hurtRange {} 0 actors.size (s.creatures.mob.any (·.hurtTicks > 0))
      if let some sk := s.ranged.skeleton then
        let start := actors.size
        let feet : Vec3 := ⟨(sk.body.x-1000*anchor.x).toInt64.toFloat/1000,
          (sk.body.y-1000*anchor.y).toInt64.toFloat/1000,(sk.body.z-1000*anchor.z).toInt64.toFloat/1000⟩
        actors := actors ++ skeletonMesh feet sk.yaw s.worldTime 0 (characterLight sk.body.x sk.body.y sk.body.z Physics.height)
        hurtRanges := hurtRange hurtRanges start actors.size (sk.hurt > 0)
      for entry in s.residents do
        let m := entry.mob
        let p := m.body
        let start := actors.size
        let feet : Vec3 := ⟨(p.x-1000*anchor.x).toInt64.toFloat/1000,
          (p.y-1000*anchor.y).toInt64.toFloat/1000,(p.z-1000*anchor.z).toInt64.toFloat/1000⟩
        let light := characterLight p.x p.y p.z (DungeonActors.dimensions m.kind).2
        let (model,hurt) : ByteArray × Bool := match m with
          | .walker w => (creatureMesh feet w.yaw s.worldTime (w.fleeTicks > 0) 0 light,w.hurtTicks > 0)
          | .skeleton k => (skeletonMesh feet k.yaw s.worldTime 0 light,k.hurt > 0)
          | .spider a => (spiderMesh feet a.yaw a.stride 0 light,a.hurt > 0)
        actors := actors ++ model
        hurtRanges := hurtRange hurtRanges start actors.size hurt
      for a in s.ranged.arrows do
        if (a.pos.x-b.x).natAbs < 48000 && (a.pos.z-b.z).natAbs < 48000 then actors := actors ++ arrowMesh a anchor
      if let some pig := s.pigs.pig then
        let start := actors.size
        let p := pig.body
        let feet : Vec3 := ⟨(p.x-1000*anchor.x).toInt64.toFloat/1000,
          (p.y-1000*anchor.y).toInt64.toFloat/1000,(p.z-1000*anchor.z).toInt64.toFloat/1000⟩
        let (body,head) := pig.renderPose
        actors := actors ++ pigMesh feet body pig.stride 0 (characterLight p.x p.y p.z Pigs.height) head
        hurtRanges := hurtRange hurtRanges start actors.size (pig.hurt > 0)
      if let some m := s.spider then
        let start := actors.size
        let p := m.body
        let feet : Vec3 := ⟨(p.x-1000*anchor.x).toInt64.toFloat/1000,(p.y-1000*anchor.y).toInt64.toFloat/1000,
          (p.z-1000*anchor.z).toInt64.toFloat/1000⟩
        actors := actors ++ spiderMesh feet m.yaw m.stride 0 (characterLight p.x p.y p.z Spider.height)
        hurtRanges := hurtRange hurtRanges start actors.size (m.hurt > 0)
      if let some cow := s.cows.animal then
        let start := actors.size
        let p := cow.body
        let feet : Vec3 := ⟨(p.x-1000*anchor.x).toInt64.toFloat/1000,(p.y-1000*anchor.y).toInt64.toFloat/1000,
          (p.z-1000*anchor.z).toInt64.toFloat/1000⟩
        let (body,head) := cow.renderPose
        actors := actors ++ cowMesh feet body cow.stride 0 (characterLight p.x p.y p.z Cows.height) head
        hurtRanges := hurtRange hurtRanges start actors.size (cow.hurt > 0)
      if let some sheep := s.sheep.animal then
        let start := actors.size
        let p := sheep.body
        let feet : Vec3 := ⟨(p.x-1000*anchor.x).toInt64.toFloat/1000,(p.y-1000*anchor.y).toInt64.toFloat/1000,
          (p.z-1000*anchor.z).toInt64.toFloat/1000⟩
        let (body,head) := sheep.renderPose
        actors := actors ++ sheepMesh feet body sheep.stride (Sheep.woolly sheep) 0 (characterLight p.x p.y p.z Sheep.height) head
        hurtRanges := hurtRange hurtRanges start actors.size (sheep.hurt > 0)
      for pose in s.deathPoses do
        let start := actors.size
        let h := match pose.kind with | .spider => Spider.height | .pig => Pigs.height | .cow | .sheep => Cows.height | .walker | .skeleton => Physics.height
        actors := actors ++ deathMesh pose anchor (min 1 (accumulator.toFloat/20)) (characterLight pose.x pose.y pose.z h)
        hurtRanges := hurtRange hurtRanges start actors.size (pose.age < DeathPose.bodyTicks)
      let oldBody := Survival.body before
      if oldBody.x != b.x || oldBody.z != b.z then lastWalk := now
      let stride := (0.65 * ((now%550).toFloat*0.011423973).sin) * (1-min 1 ((now-lastWalk).toFloat/140))
      let feet := {eye with y := eye.y-Physics.eyeHeight.toInt64.toFloat/1000}
      let boat := s.ridingBoat.bind fun i => s.boats[i]?
      let cart := s.ridingCart.bind fun i => s.carts[i]?
      let baseYaw := (boat.map fun hull => hull.yaw.toInt64.toFloat).getD yaw
      if let some hook := s.hook then
        let axes := mvp ⟨0,0,0⟩ view.yaw view.pitch 1 roll 1 hurtHeading
        let tip := if view.avatar then Avatar.rodTip feet baseYaw stride swing b.sneaking
          else Wield.rodTip eye axes phase equipHeight focal
        let localCoord := fun (n a : Int) => (n-1000*a).toInt64.toFloat/1000
        let bobber : Vec3 := ⟨localCoord hook.pos.x anchor.x,localCoord hook.pos.y anchor.y,localCoord hook.pos.z anchor.z⟩
        actors := actors ++ fishingMesh bobber tip view.eye axes height.toFloat focal
          (characterLight hook.pos.x hook.pos.y hook.pos.z 250)
      if let some (start,pos,seed) := fishingSplashStart then
        if now-start ≥ 550 then fishingSplashStart := none
        else
          let axes := mvp ⟨0,0,0⟩ view.yaw view.pitch 1 roll 1 hurtHeading
          let surface : Vec3 := ⟨(pos.x-1000*anchor.x).toInt64.toFloat/1000,
            (pos.y/1000+1-anchor.y).toInt64.toFloat,(pos.z-1000*anchor.z).toInt64.toFloat/1000⟩
          actors := actors ++ fishingSplash surface axes seed (now-start) (characterLight pos.x pos.y pos.z 250)
      if !smoke.isEmpty then
        let axes := mvp ⟨0,0,0⟩ view.yaw view.pitch 1 roll 1 hurtHeading
        let milli := fun (v : Float) => (v*1000).round.toInt64.toInt
        actors := actors ++ CartSmoke.mesh smoke anchor axes (min 1 ((now-smokeTick).toFloat/50))
          (fun p => characterLight (milli p.x) (milli (p.y-0.1)) (milli p.z) 200)
      if view.avatar then
        let relative := yaw-baseYaw
        let headYaw := max (-80) (min 80 (relative-360*((relative+180)/360).floor))
        let deathRoll := if s.health == 0 then DeathPose.angle ((now-deathStart).toFloat/20) else 0
        actors := actors ++ Avatar.mesh feet baseYaw pitch stride swing (Workbench.blockFor stack.name) (sprite avatarItem) (boat.isSome || cart.isSome) headYaw deathRoll (characterLight b.x b.y b.z Physics.height) (armour := s.armour) (sneak := b.sneaking)
      for drop in s.drops do
        if (drop.x-b.x).natAbs > 40000 || (drop.z-b.z).natAbs > 40000 || (drop.y-b.y).natAbs > 40000 then continue
        let origin : Vec3 := ⟨(drop.x-1000*anchor.x).toInt64.toFloat/1000,
          (drop.y-1000*anchor.y).toInt64.toFloat/1000,(drop.z-1000*anchor.z).toInt64.toFloat/1000⟩
        actors := actors ++ dropMesh origin drop.ageSteps (Workbench.blockFor drop.name) (sprite drop.name)
          drop.count drop.hoverSeed (accumulator.toFloat/20) (characterLight drop.x drop.y drop.z 250)
      let characterVertices := (actors.size/24).toUInt32
      for hull in s.boats do
        if (hull.x-b.x).natAbs < 40000 && (hull.z-b.z).natAbs < 40000 then
          actors := actors ++ BoatMesh.mesh hull anchor
      for cart in s.carts do
        if (cart.cell.x-b.cell.x).natAbs < 48 && (cart.cell.z-b.cell.z).natAbs < 48 then
          actors := actors ++ RailMesh.cart s.rails cart anchor
      actors := actors ++ Saplings.mesh s anchor
      for (p,age) in s.crops do
        if (p.x-anchor.x).natAbs > 32 || (p.z-anchor.z).natAbs > 32 then continue
        actors := cropMesh actors p anchor age
      for (p,furnace) in s.furnaces do
        if furnace.burn > 0 then
          actors := actors ++ furnaceGlow s.game.world p anchor (1/(max 0.15 daylight.ambient.r))
      if let some target := dig.target then
        if dig.damage > 0 && target.material != .air then
          actors := actors ++ crackMesh s.game.world target.cell anchor (dig.damage*1000).toUInt32.toNat 1000
      let membranes := PortalMesh.mesh s anchor
      actors := actors ++ membranes
      let cloudEye := Clouds.eye anchor view.eye cloudSteps accumulator
      let cloudCenter := Clouds.meshCenter cloudEye
      if !wet && cloudSection != some cloudCenter then
        uploadBatch (Clouds.mesh cloudCenter) 2
        cloudSection := some cloudCenter
      let cloudFrame := if wet || nether || inLava || caveSky then ByteArray.empty else
        Clouds.frame cloudEye cloudCenter view.yaw view.pitch aspect roll daylight focal hurtHeading
      let render := fun hud => drawFrame (matrixBytes matrix) hud (skyMesh skyCamera aspect daylight (wet || nether || inLava || caveSky))
          (lightBytes daylight view.pitch wet s.worldTime view.eye.y nether inLava) actors cloudFrame wieldFrame hurtRanges characterVertices panelVertices (membranes.size/24).toUInt32
      render overlay
      if flag pointer 43 && s.health > 0 then
        let hovered := if inventory then WorkbenchHUD.hovered s v.w mouseX mouseY else none
        let (topic,origin) := FieldNotes.context s yi pi inventory hovered
        let resume ← readNotebook s topic origin (fun book => render (overlay ++ book))
        if !resume then
          dirty := true
          break
        menuMode inventory
        prior ← millis
        dig := {}
        jumpPending := false
        dragSource := none
      else if flag bits 23 && !oldMenu && s.health > 0 then
        let commit := if let some path := save then persistSession s path else pure ()
        match ← pause s.earned (fun panel => render (overlay ++ panel)) commit with
        | .resume =>
          menuMode false
          prior ← millis
          dig := {}
          jumpPending := false
        | choice =>
          exit := if choice == .title then .title else .quit
          dirty := false
          clockDirty := false
          break
      count := count+1
    if dirty || clockDirty then if let some path := save then persistSession s path
    if frames.isSome then IO.println s!"Presented {count} native GPU frames"
  return exit

end Voxel.Native
