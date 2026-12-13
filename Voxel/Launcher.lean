import Std.Time.DateTime.Timestamp
import Voxel.Native
import Voxel.WorldLibrary

namespace Voxel.Native.Launcher
open TitleScreen

@[extern "voxel_gpu_text_input"] private opaque textInput (enabled : Bool) : IO Unit

private def browse (root : System.FilePath) (s : State) : IO State := do
  let names ← WorldLibrary.list root
  let selected := if names.isEmpty then none else some 0
  return {s with screen := .saved, worlds := names, now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val, selected, scroll := 0, message := ""}

private def present (s : State) (v : Canvas) (x y : Float) : IO Unit := do
  let zero := ByteArray.mk (Array.replicate 64 0)
  let empty := ByteArray.empty
  drawFrame zero (TitleScreen.draw v s x y (← IO.monoMsNow)) empty zero empty empty empty empty 0 0

def run (root : System.FilePath) (graphics : Graphics) (mods : Array GameMod) (seed : Option Nat := none) : IO Unit := do
  let mut splash := nextSplash none (← IO.rand 0 65535)
  let mut changeAt := (← IO.monoMsNow)+8000
  let mut state : State := {splash}
  menuMode true
  repeat
    let keys ← poll
    if keys.toNat.testBit 0 then break
    let v ← canvas
    let pointer ← menuPointer
    let (mx,my) := cursorXY v.w pointer
    let mut action : Option TitleScreen.Action := none
    repeat
      let e ← nextMenuEvent
      if e == 0 then break
      let kind := (e.toNat >>> 32)%256
      if kind == 1 then
        let (x,y) := cursorXY v.w e
        match TitleScreen.hit v state x y with
        | some .nameField => state := {state with focus := .name}
        | some .seedField => state := {state with focus := .seed}
        | other => action := other
      else if state.screen == .newWorld then
        if kind == 10 then
          state := {state with focus := if state.focus == .name then .seed else .name}
        else if kind == 8 || kind == 9 then
          let current := if state.focus == .name then state.worldName else state.seedText
          let ch := Char.ofNat (e.toNat % 2^32)
          let value := if kind == 8 then (current.dropEnd 1).toString
            else if state.focus == .seed || (ch.toNat < 127 && current.length < 32) then current.push ch
            else current
          if state.focus == .name then state := {state with worldName := value, message := ""}
          else state := {state with seedText := value, message := ""}
    if keys.toNat.testBit 23 then
      action := some (if state.screen == .title then .quit else .back)
    else if state.screen == .saved then
      let wheel := (pointer.toNat >>> 48)%256
      if wheel != 0 then
        let rows : Int := if wheel ≥ 128 then 256-(wheel : Int) else -(wheel : Int)
        state := scrollBy v state rows
      if keys.toNat.testBit 26 then state := moveSelection v state (-1)
      if keys.toNat.testBit 27 then state := moveSelection v state 1
      if keys.toNat.testBit 29 then action := some .play
    else if keys.toNat.testBit 29 then
      action := some (if state.screen == .newWorld then .create else .newGame)
    let oldScreen := state.screen
    if let some a := action then
      try
        match a with
        | .quit => break
        | .back => state := {}
        | .nameField | .seedField => pure ()
        | .newGame => state := {screen := .newWorld}
        | .loadGame => state ← browse root state
        | .select i => state := {state with selected := some i, message := ""}
        | .scrollUp => state := scrollBy v state (-1)
        | .scrollDown => state := scrollBy v state 1
        | .create | .play =>
          let path? ← if a == .create then some <$> WorldLibrary.create root state.worldName.trimAscii.toString (WorldSeed.forMenu state.seedText seed)
            else pure (state.selected.bind fun i => state.worlds[i]?.map fun entry => root / (entry.name ++ ".json"))
          if let some path := path? then
            if !(← path.pathExists) then
              state ← browse root state
              state := {state with message := "World no longer exists."}
            else
              let exit ← withWorldLock path do
                let session ← loadSession path
                textInput false
                Native.run session graphics mods (some path) none
              if exit == .quit then break
              menuMode true
              state := {}
      catch e =>
        menuMode true
        textInput (state.screen == .newWorld)
        state := {state with message := e.toString}
    if state.screen != oldScreen then textInput (state.screen == .newWorld)
    if state.screen == .title then
      let now ← IO.monoMsNow
      if oldScreen != .title || now ≥ changeAt then
        splash := nextSplash (some splash) (← IO.rand 0 65535)
        changeAt := now+8000
      state := {state with splash}
    present state v mx my

end Voxel.Native.Launcher
