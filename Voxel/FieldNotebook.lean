import Voxel.NotebookPreview

namespace Voxel.Native.FieldNotebook
open Geometry

inductive Button where | previous | next | toggle | up | down | close | blocks | poses | throws deriving BEq, Inhabited, Repr

private structure Box where
  x : Float
  y : Float
  w : Float
  h : Float

private def book (v : Canvas) : Box :=
  let w := min 530 (max 60 (v.w-18))
  ⟨(v.w-w)/2,12,w,max 76 (v.h-49)⟩

private def spread (v : Canvas) : Bool := (book v).w ≥ 304
private def columnWidth (v : Canvas) := (book v).w / (if spread v then 2 else 1) - 24
private def rows (v : Canvas) := max 1 (((book v).h-66)/11).floor.toUInt64.toNat
def visibleLines (v : Canvas) := rows v * (if spread v then 2 else 1)

private def textColumns (width : Float) := max 1 (width/6).floor.toUInt64.toNat

structure TokenHit where
  text : String
  line : Nat
  start : Nat
  stop : Nat
  deriving BEq, Repr, Inhabited

private def segments (columns : Nat) (s : String) : Array (Nat × String) := Id.run do
  let mut out := #[]
  let mut raw := 0
  for line in s.splitOn "\n" do
    let chars := line.toList.toArray
    if chars.isEmpty then out := out.push (raw,"")
    let mut start := 0
    while start < chars.size do
      let limit := min chars.size (start+max 1 columns)
      let mut stop := limit
      if limit < chars.size then
        let mut ink := false
        for i in [start:limit] do
          if chars[i]! == ' ' then
            if ink then stop := i+1
          else ink := true
      out := out.push (raw+start,String.ofList (chars.extract start stop).toList)
      start := stop
    raw := raw+chars.size+1
  return out

private def wrap (columns : Nat) (s : String) := (segments columns s).map Prod.snd

def wrapSignature (v : Canvas) (sig : String) : Array String :=
  wrap (textColumns (columnWidth v)) sig

def sourceOffset (signature : String) (v : Canvas) (hit : TokenHit) : Nat :=
  let ranges := segments (textColumns (columnWidth v)) signature
  match ranges[hit.line]? with
  | some (raw,line) => raw+min line.length hit.start
  | none => signature.length

private def wordChar (c : Char) : Bool :=
  c.isAlphanum || ['_', '\'', '′', '!', '?'].contains c ||
    (c.toNat ≥ 0x370 && c.toNat ≤ 0x3ff) || (c.toNat ≥ 0x2070 && c.toNat ≤ 0x209f)

private def tokens (line : String) (row : Nat) : Array TokenHit := Id.run do
  let chars := line.toList.toArray
  let mut found := #[]
  let mut i := 0
  while i < chars.size do
    let start := i
    let c := chars[i]!
    i := i+1
    if c.isWhitespace then continue
    if wordChar c then
      while i < chars.size && wordChar chars[i]! do i := i+1
    else if c == ':' && chars[i]? == some '=' then i := i+1
    found := found.push ⟨String.ofList (chars.extract start i).toList,row,start,i⟩
  return found

private def firstRow (v : Canvas) (lines : Array String) (offset : Nat) := min offset (lines.size-visibleLines v)

private def lineOrigin (v : Canvas) (j : Nat) : XY :=
  let b := book v
  (b.x+12+(if j ≥ rows v then b.w/2 else 0), b.y+53+(j%rows v).toFloat*11)

def tokenAt (v : Canvas) (lines : Array String) (offset : Nat) (x y : Float) : Option TokenHit := Id.run do
  let top := firstRow v lines offset
  for j in [:min lines.size (visibleLines v)] do
    let (xx,yy) := lineOrigin v j
    if x < xx || x ≥ xx+columnWidth v || y < yy || y ≥ yy+7 then continue
    let i := ((x-xx)/6).floor.toUInt64.toNat
    return (tokens lines[top+j]! (top+j)).find? (fun t => t.start ≤ i && i < t.stop)
  return none

private def inkRect (v : Canvas) (out : ByteArray) (x y w h : Float) (n : Nat) (light : Float := 1) :=
  patch v out (x,y) (x+w,y) (x+w,y+h) (x,y+h) (swatch n) light

private def glyph (c : Char) : Option (Array Nat) := match c with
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
  | '∀' => some #[17,17,17,31,10,10,4] | '∃' => some #[31,1,1,15,1,1,31]
  | '→' => some #[0,4,2,31,2,4,0] | '←' => some #[0,4,8,31,8,4,0]
  | '↔' => some #[0,0,10,31,10,0,0] | '↦' => some #[0,20,18,31,18,20,0]
  | '↑' => some #[4,14,21,4,4,4,0] | '↓' => some #[0,4,4,4,21,14,4]
  | '≤' => some #[2,4,8,16,8,4,30] | '≥' => some #[8,4,2,1,2,4,15]
  | '<' | '⟨' => some #[2,4,8,16,8,4,2] | '>' | '⟩' => some #[8,4,2,1,2,4,8]
  | '∧' => some #[0,0,4,10,10,17,17] | '∨' => some #[0,0,17,17,10,10,4]
  | '∈' => some #[0,7,8,30,8,7,0] | '∉' => some #[1,7,10,31,12,23,16]
  | '≠' => some #[1,2,31,4,31,8,16] | '=' => some #[0,0,31,0,31,0,0]
  | '¬' => some #[0,0,31,1,1,0,0] | '∅' => some #[1,14,19,21,25,14,16]
  | '∪' => some #[0,17,17,17,17,14,0] | '∩' => some #[0,14,17,17,17,17,0]
  | '∣' | '|' => some #[4,4,4,4,4,4,4] | '⊢' => some #[16,16,16,31,16,16,16]
  | '×' => some #[0,17,10,4,10,17,0] | '·' | '•' => some #[0,0,0,4,0,0,0]
  | 'λ' => some #[16,8,4,4,10,10,17] | 'α' => some #[0,0,13,18,18,18,13]
  | 'β' => some #[14,17,18,28,18,18,28] | 'γ' => some #[0,0,17,10,4,4,8]
  | 'δ' => some #[7,8,4,14,17,17,14] | 'σ' => some #[0,0,15,18,17,17,14]
  | 'τ' => some #[0,0,31,4,4,4,3] | 'φ' => some #[4,4,14,21,21,14,4]
  | 'ℕ' => some #[27,27,27,21,23,19,19] | 'ℤ' => some #[31,3,6,14,12,24,31]
  | 'ℝ' => some #[30,27,27,30,28,26,25] | '⊥' => some #[0,4,4,4,4,31,0]
  | '{' => some #[3,4,4,8,4,4,3] | '}' => some #[24,4,4,2,4,4,24]
  | '⦃' => some #[7,10,10,16,10,10,7] | '⦄' => some #[28,10,10,1,10,10,28]
  | '∘' => some #[0,0,4,10,4,0,0] | '⊆' => some #[0,15,16,16,15,0,31]
  | '∑' => some #[31,16,8,4,8,16,31] | '…' => some #[0,0,0,0,0,0,21]
  | '*' => some #[0,21,14,31,14,21,0] | '%' => some #[17,2,4,4,8,17,0]
  | '∷' => some #[0,10,0,0,10,0,0] | ';' => some #[0,4,4,0,4,4,8]
  | '"' => some #[10,10,0,0,0,0,0] | '\'' | '′' => some #[4,4,8,0,0,0,0]
  | _ => none

private def littleDigit (c : Char) : Option (Nat × Array Nat) := do
  let sub := "₀₁₂₃₄₅₆₇₈₉".toList.idxOf c
  let sup := "⁰¹²³⁴⁵⁶⁷⁸⁹".toList.idxOf c
  guard (sub < 10 || sup < 10)
  let n := min sub sup
  let digits := #[#[7,5,5,7],#[2,6,2,7],#[7,1,4,7],#[7,3,1,7],#[5,7,1,1],
    #[7,6,1,7],#[4,7,5,7],#[7,1,2,4],#[7,5,7,7],#[7,5,7,1]]
  return (if sub < 10 then 3 else 0,digits[n]!)

private def strokes (v : Canvas) (out : ByteArray) (x y scale : Float) (rows : Array Nat)
    (ink width : Nat) (brightness : Float) : ByteArray := Id.run do
  let mut out := out
  for (bits,j) in rows.toList.zipIdx do
    let mut i := 0
    while i < width do
      if bits.testBit (width-1-i) then
        let start := i
        i := i+1
        while i < width && bits.testBit (width-1-i) do i := i+1
        out := inkRect v out (x+start.toFloat*scale) (y+j.toFloat*scale) ((i-start).toFloat*scale) scale ink brightness
      else i := i+1
  return out

private def writing (v : Canvas) (out : ByteArray) (x y : Float) (s : String) (scale : Float := 1)
    (formal : Bool := false) (pale : Bool := false) (tint : Option (Nat × Float) := none) : ByteArray := Id.run do
  let mut out := out
  let mut xx := x
  let tone := if pale then 0.42 else 0.15
  for c in s.toList do
    if c != ' ' && c != '\t' then
      if let some shape := glyph c then
        let symbol := formal && c.toNat ≥ 0x2190
        out := strokes v out xx y scale shape (tint.map Prod.fst |>.getD (if symbol then 15 else 0)) 5
          (tint.map Prod.snd |>.getD (if symbol then 0.64 else tone))
      else if c.isUpper || c.isDigit || ['-', '+', '/', '.', ':'].contains c then
        if let some (n,brightness) := tint then
          out := strokes v out xx y scale (glyphRows c).toArray n 5 brightness
        else
          out := patch v out (xx,y) (xx+5*scale,y) (xx+5*scale,y+7*scale) (xx,y+7*scale) (glyphUV c) tone
      else if let some (dy,shape) := littleDigit c then
        out := strokes v out xx (y+dy.toFloat*scale) scale shape 0 3 tone
      else
        out := strokes v out xx y scale #[31,17,1,2,4,0,4] 0 5 tone
    xx := xx+6*scale
  return out

private def binding (v : Canvas) : ByteArray := Id.run do
  let b := book v
  let mut out := patch v .empty (0,0) (v.w,0) (v.w,v.h) (0,v.h) (region 255 96 1 16) 0
  out := inkRect v out (b.x-2) (b.y+2) (b.w+4) (b.h+3) 20
  out := inkRect v out (b.x-1) (b.y-2) (b.w+2) (b.h+5) 8 0.8
  out := inkRect v out b.x b.y b.w (b.h+2) 3 0.76
  out := inkRect v out b.x (b.y+1) b.w (b.h-1) 11
  if spread v then
    let center := b.x+b.w/2
    out := inkRect v out (center-3) (b.y+1) 6 (b.h-1) 3 0.9
    out := inkRect v out center b.y 1 b.h 3 0.7

  out := inkRect v out (b.x+b.w-17) (b.y-2) 5 12 8
  out := inkRect v out (b.x+b.w-17) (b.y+9) 2 2 8
  out := inkRect v out (b.x+b.w-14) (b.y+9) 2 2 8

  out := inkRect v out (b.x+2) (b.y+b.h) (b.w-4) 0.7 3 0.65
  for y in [7,15,23] do
    out := inkRect v out (b.x+4) (b.y+b.h/2+y.toFloat) 1 2 3 0.84
  return out

private def controls (v : Canvas) : Array (Button × Box) := Id.run do
  let ws : List (Button × Nat) := [(.previous,19),(.next,19),(.toggle,83),(.up,19),(.down,19),(.close,61)]
  let scale := min 1 ((v.w-8)/235)
  let mut x := (v.w-235*scale)/2
  let mut buttons : Array (Button × Box) := #[]
  for (action,width) in ws do
    buttons := buttons.push (action,⟨x,v.h-35,width.toFloat*scale,15⟩)
    x := x+(width.toFloat+3)*scale
  let gallery : List (Button × Nat) := [(.blocks,63),(.poses,88),(.throws,78)]
  x := (v.w-235*scale)/2
  for (action,width) in gallery do
    buttons := buttons.push (action,⟨x,v.h-18,width.toFloat*scale,15⟩)
    x := x+(width.toFloat+3)*scale
  return buttons

def hit (v : Canvas) (x y : Float) : Option Button :=
  ((controls v).find? (fun (_,b) => x ≥ b.x && x < b.x+b.w && y ≥ b.y && y < b.y+b.h)).map Prod.fst

private def drawControls (v : Canvas) (out : ByteArray) (formal : Bool) : ByteArray := Id.run do
  let mut out := out
  for (action,b) in controls v do
    let title := match action with
      | .previous => "←" | .next => "→" | .toggle => if formal then "Tab Notes" else "Tab Theorem"
      | .up => "↑" | .down => "↓" | .close => "V Close"
      | .blocks => "1 Blocks" | .poses => "2 Death poses" | .throws => "3 Item flight"
    out := inkRect v out b.x (b.y+1) b.w b.h 20
    out := inkRect v out b.x b.y b.w (b.h-1) 3 0.85
    out := inkRect v out (b.x+1) (b.y+1) (b.w-2) (b.h-3) 11
    let size := min 1 ((b.w-3)/(6*title.length.toFloat))
    out := writing v out (b.x+(b.w-(6*title.length.toFloat-1)*size)/2) (b.y+(15-7*size)/2) title size
  return out

private def notes (v : Canvas) (scope summary theoremName : String) : Array String × Array String :=
  let columns := textColumns (columnWidth v)
  let observed := wrap columns scope
  let declaration := #["", "Lean declaration"] ++ wrap columns theoremName
  if spread v then (observed ++ declaration,wrap columns summary)
  else (observed ++ #["", "Field note"] ++ wrap columns summary ++ declaration,#[])

private def noteRows (v : Canvas) (illustrated : Bool) := max 1 (rows v - (if illustrated then 4 else 0))

def maxOffset (v : Canvas) (scope summary theoremName : String) (lines : Array String) (formal : Bool)
    (illustrated : Bool := false) : Nat :=
  if formal then lines.size-visibleLines v
  else
    let (left,right) := notes v scope summary theoremName
    max left.size right.size - noteRows v illustrated

private def fit (width scale : Float) (text : String) : Float :=
  min scale (width/(6*max 1 text.length.toFloat))

private def tokenTint (token : String) : Nat × Float :=
  let c := token.toList.head!
  if ["∀","∃","fun","let","in","match","with","if","then","else"].contains token then (8,1)
  else if c.isDigit then (16,0.58)
  else if c.isUpper || ["α","β","γ","σ","τ","ℕ","ℤ","ℝ"].contains token then (15,0.76)
  else if !wordChar c then (2,0.76)
  else (1,0.9)

private def inspectPanel (v : Canvas) (out : ByteArray) (hover : TokenHit) (top : Nat)
    (ins : Inspector) (ms : Nat) : ByteArray := Id.run do
  let b := book v
  let j := hover.line-top
  let (_,yy) := lineOrigin v j
  let w := min 150 (if spread v then b.w/2-12 else b.w-8)
  let h : Float := 57

  let x := if spread v then b.x+(if j < rows v then b.w/2 else 0)+6 else b.x+(b.w-w)/2
  let y := if spread v then b.y+46 else if yy < b.y+b.h/2 then b.y+b.h-h-4 else b.y+4
  let mut out := inkRect v out (x+1) (y+2) w h 20 0.8
  out := inkRect v out x y w h 2 0.85
  out := inkRect v out (x+1) (y+1) (w-2) (h-2) 12
  let left := x+5
  let caption := ins.binder ++ " : " ++ ins.domain
  out := writing v out left (y+5) caption (fit (w-10) 0.94 caption)
  out := inkRect v out left (y+15) (w-10) 0.65 2 0.75
  let hasMesh := ins.subject != .text
  let modelSize := min 30 (w*0.32)
  if hasMesh then
    out := preview v out ins.subject (left+modelSize/2) (y+42) modelSize ms
  let xx := left+(if hasMesh then modelSize+2 else 0)
  let room := w-6-(xx-x)
  let label := if ins.count == 0 then "Type" else if ins.exhaustive then "Domain" else "Example"
  out := writing v out xx (y+21) label (fit room 0.8 label) false true
  out := writing v out xx (y+32) ins.value (fit room 1 ins.value)
  if ins.count > 0 then
    let rank := min ins.index (ins.count-1)
    let counter := toString (rank+1) ++ "/" ++ toString ins.count
    let sz := fit (w/3) 0.7 counter
    let right := x+w-5
    let track := max 1 (w-14-6*sz*counter.length.toFloat)
    out := inkRect v out left (y+49) track 2 2 0.92
    let thumb := min track (max 2 (track/ins.count.toFloat))
    let progress := if ins.count ≤ 1 then 0 else rank.toFloat/(ins.count-1).toFloat
    out := inkRect v out (left+progress*(track-thumb)) (y+48) thumb 4 15 0.86
    out := writing v out (right-6*sz*counter.length.toFloat) (y+47) counter sz
  return out

def drawInteractive (v : Canvas) (title scope summary theoremName : String) (lines : Array String) (offset : Nat)
    (formal : Bool) (hover : Option TokenHit) (inspector : Option Inspector) (ticksMs : Nat)
    (illustration : Option (Subject × String) := none) : ByteArray := Id.run do
  let b := book v
  let x := b.x+12
  let mut out := binding v
  out := writing v out x (b.y+8) "FIELD NOTEBOOK" (fit (b.w-40) 0.8 "FIELD NOTEBOOK") false true
  out := writing v out x (b.y+19) title (fit (b.w-28) 1.45 title)
  out := inkRect v out x (b.y+34) (b.w-24) 0.8 3 0.68
  let bodyY := b.y+53
  let last := maxOffset v scope summary theoremName lines formal illustration.isSome
  let top := min offset last
  if formal then
    out := writing v out x (b.y+39) theoremName (fit (b.w-24) 0.78 theoremName)
    for j in [:min lines.size (visibleLines v)] do
      let (xx,yy) := lineOrigin v j
      for token in tokens lines[top+j]! (top+j) do
        let tx := xx+6*token.start.toFloat
        if hover == some token then
          out := inkRect v out tx (yy-1) (6*(token.stop-token.start).toFloat) 9 4
        out := writing v out tx yy token.text 1 true false (some (tokenTint token.text))
  else
    let (left,right) := notes v scope summary theoremName
    for (col,content) in [(0,left),(1,right)] do
      if col == 1 && !spread v then continue
      let xx := x+col.toFloat*b.w/2
      let subtitle := if col == 0 then "Observed" else "Field note"
      out := writing v out xx (b.y+39) subtitle (fit (columnWidth v) 0.9 subtitle) false true
      for j in [:min (content.size-top) (noteRows v illustration.isSome)] do
        let line := content[top+j]!
        out := writing v out xx (bodyY+j.toFloat*11) line (fit (columnWidth v) 1 line) false
          (line == "Lean declaration" || line == "Field note")
    if let some (subject,caption) := illustration then
      let wide := min 198 (b.w-24)
      let x := b.x+(b.w-wide)/2
      let bottom := b.y+b.h-9
      out := inkRect v out x (bottom-41) wide 41 12
      let size := min 44 (wide*0.36)
      out := preview v out subject (x+5+size/2) (bottom-6) size ticksMs
      let label := x+size+9
      let room := wide-size-13
      out := writing v out label (bottom-31) "Example" (fit room 0.76 "Example") false true
      out := writing v out label (bottom-19) caption (fit room 0.93 caption)
  if formal && inspector.isNone then
    let hint := "Hover a binder"
    out := writing v out x (b.y+b.h-10) hint (fit ((b.w-24)*0.65) 0.72 hint) false true
  if last > 0 then
    let mark := s!"{top+1}/{last+1}"
    out := writing v out (b.x+b.w-10-4.8*mark.length.toFloat) (b.y+b.h-10) mark 0.8 false true
  if formal then
    if let some t := hover then
      if let some panel := inspector then
        if top ≤ t.line && t.line < min lines.size (top+visibleLines v) then
          out := inspectPanel v out t top panel ticksMs
  return drawControls v out formal

def draw (v : Canvas) (title scope summary theoremName : String) (lines : Array String) (offset : Nat)
    (formal : Bool) : ByteArray :=
  drawInteractive v title scope summary theoremName lines offset formal none none 0

end Voxel.Native.FieldNotebook
