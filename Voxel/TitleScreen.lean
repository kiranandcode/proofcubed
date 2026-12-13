import Voxel.NativeCanvas
import Voxel.WorldLibrary

namespace Voxel.Native.TitleScreen
open Geometry

inductive Screen where | title | newWorld | saved deriving BEq, Inhabited
inductive Action where
  | newGame | loadGame | quit | create | back | play | select (index : Nat)
  | scrollUp | scrollDown | nameField | seedField
  deriving BEq, Inhabited, Repr
inductive PauseChoice where | resume | saveToTitle | achievements deriving BEq, Inhabited, Repr

inductive Field where | name | seed deriving BEq, Inhabited

structure State where
  screen : Screen := .title
  splash : Nat := 0
  worldName : String := ""
  seedText : String := ""
  focus : Field := .name
  worlds : Array WorldLibrary.Entry := #[]
  now : Int := 0
  selected : Option Nat := none
  scroll : Nat := 0
  message : String := ""
  deriving Inhabited

private structure Box where
  x : Float
  y : Float
  w : Float
  h : Float

private def Box.contains (b : Box) (x y : Float) :=
  x ≥ b.x && x < b.x+b.w && y ≥ b.y && y < b.y+b.h

private def centeredBox (v : Canvas) (width y height : Float) : Box :=
  let w := min width (max 0 (v.w-16))
  ⟨(v.w-w)/2,y,w,height⟩

private def homeButton (v : Canvas) (i : Nat) :=
  centeredBox v 200 (v.h/2-13+24*i.toFloat) 20

private def formField (v : Canvas) (field : Field) :=
  centeredBox v 200 (v.h/2 + (if field == .name then -30 else 17)) 22

private def footer (v : Canvas) (right : Bool) : Box :=
  let b := centeredBox v 244 (v.h-38) 20
  let half := (b.w-6)/2
  ⟨b.x+(if right then half+6 else 0),b.y,half,b.h⟩

private def listBox (v : Canvas) : Box := centeredBox v 244 57 (max 22 (v.h-111))
private def visible (v : Canvas) : Nat := max 1 (((listBox v).h-4)/22).floor.toUInt64.toNat
private def maxScroll (v : Canvas) (s : State) := s.worlds.size-visible v
private def first (v : Canvas) (s : State) := min s.scroll (maxScroll v s)

def scrollBy (v : Canvas) (s : State) (rows : Int) : State :=
  {s with scroll := min (maxScroll v s) (((first v s : Nat) : Int)+rows).toNat}

theorem scroll_in_bounds (v : Canvas) (s : State) (rows : Int) :
    (scrollBy v s rows).scroll ≤ s.worlds.size :=
  Nat.le_trans (Nat.min_le_left ..) (Nat.sub_le ..)

def moveSelection (v : Canvas) (s : State) (delta : Int) : State := Id.run do
  if s.worlds.isEmpty then return {s with selected := none, scroll := 0}
  let i := match s.selected with
    | some old => min (s.worlds.size-1) ((old : Int)+delta).toNat
    | none => if delta < 0 then s.worlds.size-1 else 0
  return {s with selected := some i, scroll := max (i+1-visible v) (min (first v s) i)}

private def rowBox (v : Canvas) (j : Nat) : Box :=
  let b := listBox v
  ⟨b.x+2,b.y+2+j.toFloat*22,b.w-19,22⟩

private def arrowBox (v : Canvas) (down : Bool) : Box :=
  let b := listBox v
  ⟨b.x+b.w-15,if down then b.y+b.h-15 else b.y+2,13,13⟩

private def selected (s : State) := s.selected.any (· < s.worlds.size)

def hit (v : Canvas) (s : State) (x y : Float) : Option Action := Id.run do
  match s.screen with
  | .title =>
    for (action,i) in [Action.newGame,.loadGame,.quit].zipIdx do
      if (homeButton v i).contains x y then return some action
  | .newWorld =>
    if (formField v .name).contains x y then return some .nameField
    if (formField v .seed).contains x y then return some .seedField
    if (footer v false).contains x y && !s.worldName.trimAscii.isEmpty then return some .create
    if (footer v true).contains x y then return some .back
  | .saved =>
    if (footer v true).contains x y then return some .back
    if (footer v false).contains x y && selected s then return some .play
    if first v s > 0 && (arrowBox v false).contains x y then return some .scrollUp
    if first v s < maxScroll v s && (arrowBox v true).contains x y then return some .scrollDown
    for j in [:min (visible v) (s.worlds.size-first v s)] do
      if (rowBox v j).contains x y then return some (.select (first v s+j))
  return none

private def surface (v : Canvas) (out : ByteArray) (b : Box) (uv : RectUV) (light : Float := 1) :=
  patch v out (b.x,b.y) (b.x+b.w,b.y) (b.x+b.w,b.y+b.h) (b.x,b.y+b.h) uv light

private def backdrop (v : Canvas) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for row in [:((v.h/32).ceil.toUInt64.toNat)] do
    for col in [:((v.w/32).ceil.toUInt64.toNat)] do
      let brightness := 0.48-0.13*(row.toFloat*32/v.h)
      out := surface v out ⟨col.toFloat*32,row.toFloat*32,32,32⟩ (tile .dirt .top) brightness
  return out

private def smallGlyph : Char → Option (Array Nat)
  | 'a' => some #[0,0,14,1,15,17,15] | 'b' => some #[16,16,30,17,17,17,30]
  | 'c' => some #[0,0,14,16,16,16,14] | 'd' => some #[1,1,15,17,17,17,15]
  | 'e' => some #[0,0,14,17,31,16,14] | 'f' => some #[6,9,8,28,8,8,8]
  | 'g' => some #[0,0,15,17,15,1,14] | 'h' => some #[16,16,30,17,17,17,17]
  | 'i' => some #[4,0,12,4,4,4,14] | 'j' => some #[2,0,6,2,2,18,12]
  | 'k' => some #[16,16,18,20,24,20,18] | 'l' => some #[12,4,4,4,4,4,14]
  | 'm' => some #[0,0,26,21,21,21,21] | 'n' => some #[0,0,30,17,17,17,17]
  | 'o' => some #[0,0,14,17,17,17,14] | 'p' => some #[0,0,30,17,30,16,16]
  | 'q' => some #[0,0,15,17,15,1,1] | 'r' => some #[0,0,22,25,16,16,16]
  | 's' => some #[0,0,15,16,14,1,30] | 't' => some #[8,8,28,8,8,9,6]
  | 'u' => some #[0,0,17,17,17,19,13] | 'v' => some #[0,0,17,17,17,10,4]
  | 'w' => some #[0,0,17,17,21,21,10] | 'x' => some #[0,0,17,10,4,10,17]
  | 'y' => some #[0,0,17,17,15,1,14] | 'z' => some #[0,0,31,2,4,8,31]
  | '(' => some #[2,4,8,8,8,4,2] | ')' => some #[8,4,2,2,2,4,8]
  | '[' => some #[14,8,8,8,8,8,14] | ']' => some #[14,2,2,2,2,2,14]
  | '&' => some #[12,18,20,8,21,18,13] | '#' => some #[10,31,10,10,31,10,0]
  | '_' => some #[0,0,0,0,0,0,31] | ',' => some #[0,0,0,0,0,4,8]
  | '!' => some #[4,4,4,4,4,0,4] | '?' => some #[14,17,1,2,4,0,4]
  | _ => none

private def letters (v : Canvas) (out : ByteArray) (x y : Float) (s : String) (scale light : Float) : ByteArray := Id.run do
  let mut out := out
  let mut left := x
  for ch in s.toList do
    if let some rows := smallGlyph ch then
      for (bits,j) in rows.toList.zipIdx do
        let mut i := 0
        while i < 5 do
          if bits.testBit (4-i) then
            let start := i
            i := i+1
            while i < 5 && bits.testBit (4-i) do i := i+1
            out := surface v out ⟨left+start.toFloat*scale,y+j.toFloat*scale,(i-start).toFloat*scale,scale⟩ (swatch 0) light
          else i := i+1
    else if ch.isUpper || ch.isDigit || ['-', '+', '/', '.', ':'].contains ch then
      out := surface v out ⟨left,y,5*scale,7*scale⟩ (glyphUV ch) light
    else if ch != ' ' then
      out := surface v out ⟨left,y+scale,5*scale,5*scale⟩ (swatch 0) light
      out := surface v out ⟨left+scale,y+2*scale,3*scale,3*scale⟩ (swatch 19)
    left := left+6*scale
  return out

private def text (v : Canvas) (out : ByteArray) (x y : Float) (s : String) (scale : Float := 1)
    (light : Float := 1) :=
  letters v (letters v out (x+scale) (y+scale) s scale 0.16) x y s scale light

private def centerText (v : Canvas) (out : ByteArray) (b : Box) (s : String) (scale : Float := 1)
    (light : Float := 1) :=
  text v out (b.x+(b.w-(6*s.length.toFloat-1)*scale)/2) (b.y+(b.h-7*scale)/2) s scale light

private def button (v : Canvas) (out : ByteArray) (b : Box) (s : String) (hover enabled : Bool) :=
  let back := surface v out b (swatch 20)
  let border := rect v back (b.x+1) (b.y+1) (b.w-2) (b.h-2) (swatch (if enabled && hover then 12 else 18))
  let shadow := rect v border (b.x+2) (b.y+2) (b.w-3) (b.h-3) (swatch 19)
  let face := rect v shadow (b.x+2) (b.y+2) (b.w-4) (b.h-4)
    (swatch (if !enabled then 19 else if hover then 21 else 18))
  centerText v face b s 1 (if enabled then 1 else 0.54)

def gameTitle := "ProofCubed"

private def logoLetters := gameTitle.toUpper.toList.map Geometry.glyphRows

private def logo (v : Canvas) (out : ByteArray) : ByteArray := Id.run do
  let cells := 6*gameTitle.length
  let size := min 4.45 ((v.w-22)/cells.toFloat)
  let left := (v.w-(cells-1).toFloat*size)/2
  let top := v.h/2-82
  let mut result := out
  for depth in [true,false] do
    for (letter,k) in logoLetters.zipIdx do
      for (line,j) in letter.zipIdx do
        for i in [:5] do
          if line.testBit (4-i) then
            let x := left+(k*6+i).toFloat*size
            let y := top+j.toFloat*size
            if depth then
              result := surface v result ⟨x+size*0.45,y+size*0.85,size+0.12,size+0.12⟩ (tile .stone .top) 0.22
            else
              result := surface v result ⟨x,y,size+0.07,size+0.07⟩ (tile .stone .top) (1.35+0.15*((i+j+k)%3).toFloat)
              if j == 0 || !((letter[j-1]?.getD 0).testBit (4-i)) then
                result := surface v result ⟨x,y,size,0.65⟩ (swatch 17)
  return result

private def phrases := #["Proof by pickaxe!", "By induction!", "Trees have types!", "Check your cubes!",
  "Blocks all the way!", "Proof in the pudding!", "Try a tiny theorem!", "Count your cobble!"]

def nextSplash (previous : Option Nat) (seed : Nat) : Nat :=
  match previous with
  | none => seed % phrases.size
  | some i => (i+1+seed%(phrases.size-1)) % phrases.size

def splashPulse (elapsedMs : Nat) :=
  1.8 - 0.1 * Float.abs (Float.sin ((elapsedMs%1000).toFloat*(2*3.141592653589793/1000)))

private structure SplashRun where
  x : Nat
  y : Nat
  width : Nat
  deriving Inhabited

private structure SplashArt where
  width : Nat
  runs : Array SplashRun
  deriving Inhabited

private def splashGlyph (c : Char) : Array Nat := match c with
  | 'P' => #[30,17,17,30,16,16,16] | 'B' => #[30,17,17,30,17,17,30]
  | 'T' => #[31,4,4,4,4,4,4] | 'C' => #[14,17,16,16,16,17,14]
  | _ => (smallGlyph c).getD #[]

private def packSplash (s : String) : SplashArt := Id.run do
  let mut advance := 0
  let mut ink := #[]
  for c in s.toList do
    let glyph := splashGlyph c
    if glyph.isEmpty then
      advance := advance+4
    else
      let mut left := 5
      let mut right := 0
      for row in glyph do
        for x in [:5] do
          if row.testBit (4-x) then
            left := min left x
            right := max right (x+1)
      for (row,y) in glyph.toList.zipIdx do
        let mut x := left
        while x < right do
          if row.testBit (4-x) then
            let start := x
            x := x+1
            while x < right && row.testBit (4-x) do x := x+1
            ink := ink.push ⟨advance+start-left,y,x-start⟩
          else x := x+1
      advance := advance+right-left+1
  return ⟨advance-1,ink⟩

private def splashes := phrases.map packSplash

private structure SplashPose where
  x : Float
  y : Float
  scale : Float

private def cos20 : Float := 0.9396926207859084
private def sin20 : Float := 0.3420201433256687

private def splashPose (v : Canvas) (width : Float) (elapsedMs : Nat) : SplashPose := Id.run do
  let left := -width/2; let right := width/2+1

  let minX := left*cos20-8*sin20; let maxX := right*cos20
  let minY := -right*sin20-8*cos20; let maxY := -left*sin20
  let fit := min ((v.w-4)/(maxX-minX)) ((v.h-4)/(maxY-minY))
  let scale := max 0 (min fit (splashPulse elapsedMs*100/(width+32)))
  let x := max (2-scale*minX) (min (v.w-2-scale*maxX) (v.w/2+90))
  let y := max (2-scale*minY) (min (v.h-2-scale*maxY) (v.h/2-50))
  return ⟨x,y,scale⟩

private def SplashPose.point (s : SplashPose) (u v : Float) : XY :=
  (s.x+s.scale*(cos20*u+sin20*v),s.y+s.scale*(-sin20*u+cos20*v))

def drawSplash (v : Canvas) (out : ByteArray) (choice elapsedMs : Nat) : ByteArray := Id.run do
  let art := splashes[choice%splashes.size]!
  let pose := splashPose v art.width.toFloat elapsedMs
  let mut out := out
  for shadow in [true,false] do
    let d : Float := if shadow then 1 else 0
    let light : Float := if shadow then 0.24 else 1
    for run in art.runs do
      let u := run.x.toFloat-art.width.toFloat/2+d
      let w := run.width.toFloat
      let y := run.y.toFloat-8+d
      out := patch v out (pose.point u y) (pose.point (u+w) y) (pose.point (u+w) (y+1))
        (pose.point u (y+1)) (swatch 22) light
  return out

private def maxChars (w : Float) := ((max 0 w)/6).floor.toUInt64.toNat

private def shorten (s : String) (limit : Nat) :=
  if s.length ≤ limit then s else (s.take (limit-3)).toString++"..."

def draw (v : Canvas) (s : State) (mouseX mouseY : Float) (elapsedMs : Nat := 0) : ByteArray := Id.run do
  let mut out := backdrop v
  let over := hit v s mouseX mouseY
  match s.screen with
  | .title =>
    out := drawSplash v (logo v out) s.splash elapsedMs
    for ((action,title),i) in [(Action.newGame,"New Game"),(.loadGame,"Load Saved Game"),(.quit,"Quit")].zipIdx do
      out := button v out (homeButton v i) title (over == some action) true
  | .newWorld =>
    out := centerText v out (centeredBox v 240 35 20) "New Game" 1.5
    for (target,label,value) in [(Field.name,"World Name",s.worldName),(.seed,"Seed (optional)",s.seedText)] do
      let field := formField v target
      out := text v out field.x (field.y-14) label
      out := surface v out field (swatch 17)
      out := rect v out (field.x+1) (field.y+1) (field.w-2) (field.h-2) (swatch 20)
      let shown := (value.takeEnd (maxChars (field.w-12))).toString
      out := text v out (field.x+5) (field.y+7) shown
      if s.focus == target then
        out := rect v out (field.x+5+6*shown.length.toFloat) (field.y+6) 1 9 (swatch 0)
    out := button v out (footer v false) "Create" (over == some .create) (!s.worldName.trimAscii.isEmpty)
    out := button v out (footer v true) "Back" (over == some .back) true
  | .saved =>
    out := centerText v out (centeredBox v 240 24 20) "Load Saved Game" 1.5
    let b := listBox v
    out := surface v out b (swatch 19)
    out := rect v out (b.x+1) (b.y+1) (b.w-2) (b.h-2) (swatch 20)
    if s.worlds.isEmpty then out := centerText v out b "No saved worlds" 1 0.75
    for j in [:min (visible v) (s.worlds.size-first v s)] do
      let i := first v s+j
      let row := rowBox v j
      if s.selected == some i || over == some (.select i) then
        out := surface v out ⟨row.x,row.y,row.w,row.h-1⟩ (swatch (if s.selected == some i then 21 else 19))
      out := icon v out (row.x+13) (row.y+3) .grass
      let entry := s.worlds[i]!
      out := text v out (row.x+27) (row.y+3) (shorten entry.name (maxChars (row.w-32)))
      out := text v out (row.x+27) (row.y+13) (entry.age s.now) 0.75 0.76
    for down in [false,true] do
      let a := arrowBox v down
      let enabled := if down then first v s < maxScroll v s else first v s > 0
      out := surface v out a (swatch (if enabled && a.contains mouseX mouseY then 21 else 19))
      for i in [:4] do
        let dy := if down then 3-i else i
        out := rect v out (a.x+6-i.toFloat) (a.y+4+dy.toFloat) (1+2*i.toFloat) 1 (swatch (if enabled then 0 else 18))
    out := button v out (footer v false) "Play" (over == some .play) (selected s)
    out := button v out (footer v true) "Back" (over == some .back) true
  if !s.message.isEmpty then
    out := centerText v out (centeredBox v (v.w-10) (v.h-15) 12) (shorten s.message (maxChars (v.w-20)))
  return out

private def pauseButton (v : Canvas) (quit : Bool) := centeredBox v 200 (v.h/2-8+(if quit then 21 else 0)) 20

private def achievementsButton (v : Canvas) : Box := ⟨(v.w/2).floor-100,(v.h/4).floor+32,98,20⟩

def pauseHit (v : Canvas) (x y : Float) : Option PauseChoice :=
  if (pauseButton v false).contains x y then some .resume
  else if (pauseButton v true).contains x y then some .saveToTitle
  else if (achievementsButton v).contains x y then some .achievements else none

def drawPaused (v : Canvas) (x y : Float) : ByteArray := Id.run do
  let mut out := surface v ByteArray.empty ⟨0,0,v.w,v.h⟩ (region 255 96 1 16) 0
  out := centerText v out (centeredBox v 240 (v.h/2-54) 20) "Game Menu" 1.5
  let over := pauseHit v x y
  out := button v out (pauseButton v false) "Back to Game" (over == some .resume) true
  out := button v out (achievementsButton v) "Milestones" (over == some .achievements) true
  return button v out (pauseButton v true) "Save and Quit to Title" (over == some .saveToTitle) true

end Voxel.Native.TitleScreen
