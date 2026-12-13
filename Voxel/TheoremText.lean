import Lean

open Lean Elab Term Meta Widget

namespace Voxel.TheoremText

inductive Domain where
  | block | pos | nat | session | entityKind | motion | boat | cart | furnace | cellClicks | other
  deriving Repr, BEq, Inhabited

inductive Role where
  | quantifier | binder | typeName | reference
  deriving Repr, BEq, Inhabited

structure Span where
  start : Nat
  stop : Nat
  role : Role
  binderId : Nat
  binderName : String
  typeText : String
  domain : Domain
  deriving Repr, BEq, Inhabited

structure Statement where
  name : String
  text : String
  spans : Array Span
  deriving Repr, BEq, Inhabited

private def checkedType (id : Syntax) : TermElabM (Name × Expr) := do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let .thmInfo info ← getConstInfo name | throwErrorAt id "Expected a theorem"
  if (← collectAxioms name).contains ``sorryAx then
    throwErrorAt id "The notebook cannot display a theorem with an unfinished proof"
  return (name, info.type)

elab "theoremText% " id:ident : term => do
  let (name, type) ← checkedType id
  let statement := (← Meta.ppExpr type).pretty 96
  elabTerm (← `(($(quote name.toString), $(quote statement)))) none

private structure Node where
  pos : SubExpr.Pos
  start : Nat
  tree : TaggedText (Nat × Nat)

private def Node.range (node : Node) : Nat × Nat := Id.run do
  let chars := node.tree.stripTags.toList
  let start := node.start + (chars.takeWhile Char.isWhitespace).length
  let stop := node.start + chars.length - (chars.reverse.takeWhile Char.isWhitespace).length
  return (start, stop)

private partial def children (tree : TaggedText (Nat × Nat)) (start : Nat) :
    Nat × Array Node := Id.run do
  match tree with
  | .text s => return (start + s.length, #[])
  | .tag (pos, _) sub => return (start + sub.stripTags.length, #[⟨pos, start, sub⟩])
  | .append parts =>
    let mut offset := start
    let mut nodes := #[]
    for part in parts do
      let (next, found) := children part offset
      offset := next
      nodes := nodes ++ found
    return (offset, nodes)

private def termAt (infos : SubExpr.PosMap Info) (pos : SubExpr.Pos) : Option TermInfo :=
  match infos.get? pos with
  | some (.ofTermInfo i) => some i
  | some (.ofDelabTermInfo i) => some i.toTermInfo
  | _ => none

private partial def isExtra (p : SubExpr.Pos) : Bool :=
  if p.isRoot then p != SubExpr.Pos.root else isExtra p.tail

private partial def inTelescope (root p : SubExpr.Pos) : Bool :=
  p == root || (!p.isRoot && p.head == 1 && inTelescope root p.tail)

private def domainOf (type : Expr) : MetaM Domain := do
  let type ← withReducible <| whnf type
  return match type with
    | .app (.const `List _) (.const `Voxel.Workbench.CellClick _) => .cellClicks
    | .const `Voxel.Block _ => .block
    | .const `Voxel.Pos _ => .pos
    | .const `Nat _ => .nat
    | .const `Voxel.Session _ => .session
    | .const `Voxel.DeathPose.Kind _ => .entityKind
    | .const `Voxel.ThrowMotion.Motion _ => .motion
    | .const `Voxel.Boats.Hull _ => .boat
    | .const `Voxel.Furnaces.State _ => .furnace
    | .const `Voxel.Rails.Cart _ => .cart
    | _ => .other

private structure Found where
  binders : Std.HashMap FVarId Span := {}
  spans : Array Span := #[]

private abbrev Scan := StateT Found MetaM

private def scanForall (infos : SubExpr.PosMap Info) (node : Node) (nodes : Array Node) :
    Scan Unit := do
  let mut first : Option Span := none
  let mut group : Option Span := none
  for child in nodes do
    let some info := termAt infos child.pos | continue
    let (start, stop) := child.range
    if isExtra child.pos then
      let some id := info.expr.fvarId? | continue
      let some decl := info.lctx.find? id | continue
      let (domain, typeText) ← liftM <| withLCtx' info.lctx do
        return (← domainOf decl.type, (← Meta.ppExpr decl.type).pretty 96)
      let span : Span := ⟨start, stop, .binder, start, child.tree.stripTags.trimAscii.toString,
        typeText, domain⟩
      modify fun s => { binders := s.binders.insert id span, spans := s.spans.push span }
      first := first.orElse fun _ => some span
      group := group.orElse fun _ => some span
    else if !child.pos.isRoot && child.pos.head == 0 && inTelescope node.pos child.pos.tail then
      if let some binder := group then
        modify fun s => { s with spans := s.spans.push { binder with start, stop, role := .typeName } }
      group := none
  if let some binder := first then

    let prefixEnd := nodes[0]?.map (·.start) |>.getD node.start
    let chars := node.tree.stripTags.toList.take (prefixEnd - node.start)
    if let some index := chars.findIdx? (· == '∀') then
      let start := node.start + index
      modify fun s => { s with spans := s.spans.push { binder with start, stop := start+1, role := .quantifier } }

private partial def scan (infos : SubExpr.PosMap Info) (node : Node) : Scan Unit := do
  let (_, nodes) := children node.tree node.start
  if let some info := termAt infos node.pos then
    if info.expr.isForall && info.stx.getKind == ``Parser.Term.forall then
      scanForall infos node nodes
    else if !isExtra node.pos then
      if let some id := info.expr.fvarId? then
        if let some binder := (← get).binders[id]? then
          let (start, stop) := node.range
          modify fun s => { s with spans := s.spans.push { binder with start, stop, role := .reference } }
  for child in nodes do scan infos child

private def Domain.ctor : Domain → Name
  | .cellClicks => ``Domain.cellClicks
  | .block => ``Domain.block | .pos => ``Domain.pos | .nat => ``Domain.nat
  | .session => ``Domain.session | .entityKind => ``Domain.entityKind | .other => ``Domain.other
  | .motion => ``Domain.motion | .boat => ``Domain.boat | .cart => ``Domain.cart | .furnace => ``Domain.furnace

private def Role.ctor : Role → Name
  | .quantifier => ``Role.quantifier | .binder => ``Role.binder
  | .typeName => ``Role.typeName | .reference => ``Role.reference

private def Span.literal (span : Span) : Expr :=
  mkAppN (mkConst ``Span.mk) #[toExpr span.start, toExpr span.stop, mkConst span.role.ctor,
    toExpr span.binderId, toExpr span.binderName, toExpr span.typeText, mkConst span.domain.ctor]

elab "theoremHover% " id:ident : term => do
  let (name, type) ← checkedType id
  let ⟨fmt, infos⟩ ← PrettyPrinter.ppExprWithInfos type
  let tree := TaggedText.prettyTagged fmt 0 96
  let (_, roots) := children tree 0
  let (_, found) ← (roots.forM (scan infos)).run {}
  let spans := found.spans.qsort fun a b => a.start < b.start || (a.start == b.start && a.stop < b.stop)
  return mkAppN (mkConst ``Statement.mk) #[toExpr name.toString, toExpr tree.stripTags,
    ← mkArrayLit (mkConst ``Span) (spans.map Span.literal).toList]

end Voxel.TheoremText
