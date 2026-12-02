import Yulang.GeneralDeclarativeI65I74SurfaceA1Goal570

/-! I-111 S1, freeze only. Source bytes and exact lexical owners, not
a type checker, a Rust parser, or a new entry to the frozen C570 goal. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
abbrev Bytes := List UInt8

structure Slice where
  span : Span
  bytes : Bytes
  deriving DecidableEq, Repr

def sourceSlice (f : File) (span : Span) : Bytes :=
  (f.text.toUTF8.extract span.startByte span.endByte).data.toList

/-- Only the statement header. The child ranges and payloads live
separately, so a copied located Statement is not this tape's row. -/
inductive Header
  | enumDecl (name tag : String)
  | roleDecl (name binder receiver method : String)
  | implDecl (role : String) (head : Head) (method receiver argument : String)
  | recursiveDecl (name param field callee argument : String)
  | callDecl (binding method : String)
  deriving DecidableEq, Repr

def headerOf : Statement → Header
  | .enum n t => .enumDecl n t
  | .role n b r m _ => .roleDecl n b r m
  | .implementation d =>
    .implDecl d.roleName d.head d.method d.receiverBinder d.argumentBinder
  | .recursive r => .recursiveDecl r.name r.param r.field r.callee r.argument
  | .invocation c => .callDecl c.binding c.method

structure Top where
  raw : Slice
  header : Header
  deriving DecidableEq, Repr

inductive Site
  | roleMember
  | literalWhere
  | implMember
  | recursiveRhs
  | callRhs
  | receiverItem
  deriving DecidableEq, Repr

def Site.rank : Site → Nat
  | .roleMember => 0
  | .literalWhere => 1
  | .implMember => 2
  | .recursiveRhs => 3
  | .callRhs => 4
  | .receiverItem => 5

inductive Piece
  | roleSignature
  | clause (written : Clause)
  /-- Quoted bytes with their C570 payload, not its evaluated value.
  This field does not certify the absence of interpolation. -/
  | memberQuoted (written : String)
  | recursiveExpr
  | callExpr
  | listItem (written : Operand)
  deriving DecidableEq, Repr

def Piece.site : Piece → Site
  | .roleSignature => .roleMember
  | .clause _ => .literalWhere
  | .memberQuoted _ => .implMember
  | .recursiveExpr => .recursiveRhs
  | .callExpr => .callRhs
  | .listItem _ => .receiverItem

structure Child where
  owner : Nat
  raw : Slice
  piece : Piece
  deriving DecidableEq, Repr

def Child.order (c : Child) : Nat := 6*c.owner + c.piece.site.rank

inductive LinkSite
  | implRole
  | rigidHead
  | whereRole
  | whereBinder
  | selfCallee
  | selfArgument
  | methodRole
  | receiverSource
  deriving DecidableEq, Repr

def LinkSite.rank : LinkSite → Nat
  | .implRole => 0
  | .rigidHead => 1
  | .whereRole => 2
  | .whereBinder => 3
  | .selfCallee => 4
  | .selfArgument => 5
  | .methodRole => 6
  | .receiverSource => 7

/-- An address in syntax, not an authored typed receipt. The owner and
the target are statement ordinals, even for conflicting impl heads. -/
structure Link where
  owner : Nat
  site : LinkSite
  target : Nat
  deriving DecidableEq, Repr

def Link.address (a : Link) : Nat := 8*a.owner + a.site.rank

def Link.before (a b : Link) : Prop :=
  a.address < b.address ∨ (a.address = b.address ∧ a.target < b.target)

structure Tape where
  byteLength : Nat
  top : List Top
  children : List Child
  registry : List Nat
  links : List Link
  gaps : List Bytes
  callOwner : Nat
  deriving DecidableEq, Repr

def Tape.child (t : Tape) (i : Nat) (site : Site) : Option Child :=
  t.children.find? fun x => decide (x.owner = i ∧ x.piece.site = site)

def Tape.atStatement (t : Tape) (i : Nat) : Option (Located Statement) := do
  let row ← t.top[i]?
  let data ← match row.header with
    | .enumDecl n tag => some (.enum n tag)
    | .roleDecl n b r m => do
      let sig ← t.child i .roleMember
      let .roleSignature := sig.piece | none
      some (.role n b r m sig.raw.span)
    | .implDecl r hd m x a => do
      let body ← t.child i .implMember
      let .memberQuoted txt := body.piece | none
      let clause ← match t.child i .literalWhere with
        | none => some none
        | some found => match found.piece with
          | .clause written => some (some ⟨found.raw.span,written⟩)
          | _ => none
      some (.implementation ⟨r,hd,clause,m,x,a,⟨body.raw.span,txt⟩⟩)
    | .recursiveDecl n p field callee arg => do
      let body ← t.child i .recursiveRhs
      let .recursiveExpr := body.piece | none
      some (.recursive ⟨n,p,body.raw.span,field,callee,arg⟩)
    | .callDecl binding m => do
      let call ← t.child i .callRhs
      let item ← t.child i .receiverItem
      let .callExpr := call.piece | none
      let .listItem written := item.piece | none
      some (.invocation ⟨binding,m,call.raw.span,⟨item.raw.span,written⟩⟩)
  some ⟨row.raw.span,data⟩

def Tape.rebuildStatements (t : Tape) : Option (List (Located Statement)) :=
  (List.range t.top.length).mapM t.atStatement

def Tape.rebuildBytes (t : Tape) : Bytes :=
  (t.gaps.zip t.top).flatMap (fun (gap,row) => gap ++ row.raw.bytes) ++
    t.gaps[t.top.length]?.getD []

def Tape.gapSpan (t : Tape) (i : Nat) : Span :=
  let start := if i = 0 then 0 else (t.top[i-1]?.map (·.raw.span.endByte)).getD t.byteLength
  let finish := (t.top[i]?.map (·.raw.span.startByte)).getD t.byteLength
  ⟨start,finish⟩

/-- Independent event specification, using the parsed source and its
local ownership, not the decoder or a well-formed output premise. -/
def OriginalPieceAt (f : File) (i : Nat) (part : Piece) (span : Span) : Prop :=
  ∃ row, f.statements[i]? = some row ∧
    Span.inside row.span span = true ∧
    match row.value,part with
    | .role _ _ _ _ member,.roleSignature => span = member
    | .implementation d,.clause written => d.prereq = some ⟨span,written⟩
    | .implementation d,.memberQuoted written => d.rhs = ⟨span,written⟩
    | .recursive r,.recursiveExpr => span = r.rhs
    | .invocation c,.callExpr => span = c.site
    | .invocation c,.listItem written => c.item = ⟨span,written⟩
    | _,_ => False

def OriginalLink (f : File) (a : Link) : Prop :=
  match a.site with
  | .implRole => ∃ d, ImplAt f a.owner d ∧ RoleAt f a.target d.roleName d.method
  | .rigidHead => ∃ d n, ImplAt f a.owner d ∧ d.head = .named n ∧ DeclTypeAt f a.target n
  | .whereRole => ∃ d clause, ImplAt f a.owner d ∧ d.prereq = some clause ∧
      DeclRoleAt f a.target clause.value.roleName
  | .whereBinder => ∃ d clause, ImplAt f a.owner d ∧ d.prereq = some clause ∧
      d.head = .list clause.value.binder ∧ a.target = a.owner
  | .selfCallee => ∃ r, RecAt f a.owner r ∧ r.callee = r.name ∧ a.target = a.owner
  | .selfArgument => ∃ r, RecAt f a.owner r ∧ r.argument = r.param ∧ a.target = a.owner
  | .methodRole => ∃ c n, CallAt f a.owner c ∧ RoleAt f a.target n c.method
  | .receiverSource => ∃ c, CallAt f a.owner c ∧
      (SourceItem f c.item.value (.inl a.target) ∨
        (SourceItem f c.item.value (.inr a.target) ∧ a.target < a.owner))

/-- Two-way coverage: no missing or invented children, no lost
duplicate impls, no unowned body, no selection filtering. -/
structure ExactTape (f : File) (q : Nat) (c : Call) (t : Tape) : Prop where
  sourceLength : t.byteLength = f.text.utf8ByteSize
  topCount : t.top.length = f.statements.length
  topExact : ∀ (i : Nat) (row : Top), t.top[i]? = some row ↔ ∃ src : Located Statement, f.statements[i]? = some src ∧
    row.raw.span = src.span ∧ row.header = headerOf src.value ∧ row.raw.bytes = sourceSlice f src.span
  childOrder : t.children.Pairwise fun x y => x.order < y.order
  childrenExact : ∀ entry, entry ∈ t.children ↔
    OriginalPieceAt f entry.owner entry.piece entry.raw.span ∧ entry.raw.bytes = sourceSlice f entry.raw.span
  allRegistry : t.registry = (registryOrigins f).map Prod.snd
  registryRead : ∀ j source impl, LookupImpl f j source impl ↔
    t.registry[j]? = some source ∧
      (t.atStatement source).map Located.value = some (.implementation impl)
  linkOrder : t.links.Pairwise Link.before
  allLinks : ∀ a, a ∈ t.links ↔ OriginalLink f a
  gapCount : t.gaps.length = f.statements.length + 1
  gapsExact : ∀ i, i ≤ f.statements.length →
    t.gaps[i]? = some (sourceSlice f (t.gapSpan i)) ∧
      (sourceSlice f (t.gapSpan i)).all (· == 10) = true
  wholeBytes : t.rebuildBytes = f.text.toUTF8.data.toList
  wholeSyntax : t.rebuildStatements = some f.statements
  actualCall : t.callOwner = q ∧
    (t.atStatement t.callOwner).map Located.value = some (.invocation c)

/-- I-111 S1, round 1. The only caller facts are the frozen syntax
domain and an actual call in it. Neither soundness of an external
parser nor a checker's chosen result, model, or typed author is input. -/
def SurfaceS1Goal573 : Prop :=
  ∃ emit : File → Nat → Option Tape,
    ∀ (f : File) (q : Nat) (c : Call), SyntaxScope f → CallAt f q c →
      ∃ tape, emit f q = some tape ∧ ExactTape f q c tape

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
