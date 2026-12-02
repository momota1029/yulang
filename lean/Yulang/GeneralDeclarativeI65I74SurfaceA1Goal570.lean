import Yulang.GeneralDeclarativeI65I74FlatDispatch481
import Yulang.GeneralDeclarativeI65I74BeforeCaptureEvent475

/-!
# I-111, option 1: fixed surface NoFalseRejection (A) target

Definitions only. The AST is an independent, located grammar, not the
Rust parser's authenticated CST and not the checker's typed input. The
syntax stage must relate it to concrete source bytes (including the
nested unary list application) without filtering by acceptance.
-/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Dictionary)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeHead320 (Equation)
open Flat481 (FlatReport FlatWitness check_full_flat)
open InputCoordinates475 (registryAt rawAt)

structure Span where
  startByte : Nat
  endByte : Nat
  deriving DecidableEq, Repr

structure Located (α : Type) where
  span : Span
  value : α
  deriving DecidableEq, Repr

inductive Head where
  | named (typeName : String)
  | list (binder : String)
  deriving DecidableEq, Repr

structure Clause where
  binder : String
  roleName : String
  deriving DecidableEq, Repr

/-- An output-free impl with one explicit receiver-method body. -/
structure Impl where
  roleName : String
  head : Head
  prereq : Option (Located Clause)
  method : String
  receiverBinder : String
  argumentBinder : String
  rhs : Located String
  deriving DecidableEq, Repr

/-- One int parameter and a one-field closed record body. The two
names in its written invocation are retained for lexical binding. -/
structure RecBinder where
  name : String
  param : String
  rhs : Span
  field : String
  callee : String
  argument : String
  deriving DecidableEq, Repr

inductive Operand where
  | variant (typeName tag : String)
  | recCall (functionName : String) (argument : Nat)
  deriving DecidableEq, Repr

/-- Singleton list receiver and unit method argument are syntax here,
not facts about a pretyped call. -/
structure Call where
  binding : String
  method : String
  site : Span
  item : Located Operand
  deriving DecidableEq, Repr

inductive Statement where
  | enum (name tag : String)
  | role (name binder receiver method : String) (member : Span)
  | implementation (src : Impl)
  | recursive (src : RecBinder)
  | invocation (src : Call)
  deriving DecidableEq, Repr

structure File where
  text : String
  statements : List (Located Statement)

def atStmt (f : File) (i : Nat) : Option Statement :=
  (f.statements[i]?).map Located.value

/-- Absolute statement identity is distinct from registry ordinal,
which counts only impl rows. -/
def key (i : Nat) : Nat := i + 16
def listKey : Nat := 1
def returned (i : Nat) : Nat := 4 * i
def rhsType (i : Nat) : Nat := 4 * i + 1
def receiverType (i : Nat) : Nat := 4 * i + 2
def itemType (i : Nat) : Nat := 4 * i + 3

def RoleAt (f : File) (i : Nat) (role method : String) : Prop :=
  ∃ b r member, atStmt f i = some (.role role b r method member)

def EnumAt (f : File) (i : Nat) (name tag : String) : Prop :=
  atStmt f i = some (.enum name tag)

def ImplAt (f : File) (i : Nat) (s : Impl) : Prop :=
  atStmt f i = some (.implementation s)

def CallAt (f : File) (i : Nat) (c : Call) : Prop :=
  atStmt f i = some (.invocation c)

def RecAt (f : File) (i : Nat) (r : RecBinder) : Prop :=
  atStmt f i = some (.recursive r)

def Span.inside (outer span : Span) : Bool :=
  decide (outer.startByte ≤ span.startByte ∧ span.startByte < span.endByte ∧
    span.endByte ≤ outer.endByte)

def TypeNames (f : File) : List String :=
  f.statements.filterMap fun s => match s.value with | .enum n _ => some n | _ => none

def RoleNames (f : File) : List String :=
  f.statements.filterMap fun s => match s.value with | .role n _ _ _ _ => some n | _ => none

def ValueNames (f : File) : List String :=
  f.statements.filterMap fun s => match s.value with
  | .recursive r => some r.name
  | .invocation c => some c.binding
  | _ => none

def RoleRows (f : File) : List (Nat × String × String) :=
  f.statements.zipIdx.filterMap fun (s,i) => match s.value with
  | .role n _ _ m _ => some (i,n,m)
  | _ => none

def DeclTypeAt (f : File) (i : Nat) (name : String) : Prop :=
  ∃ tag, EnumAt f i name tag

def DeclRoleAt (f : File) (i : Nat) (name : String) : Prop :=
  ∃ method, RoleAt f i name method

def DeclRecAt (f : File) (i : Nat) (name : String) : Prop :=
  ∃ r, RecAt f i r ∧ r.name = name

def NameScope (f : File) : Bool :=
  decide ((TypeNames f).Nodup ∧ (RoleNames f).Nodup ∧ (ValueNames f).Nodup)

def SpanScope (f : File) : Bool :=
  f.statements.all fun s =>
    Span.inside ⟨0,f.text.utf8ByteSize⟩ s.span &&
      match s.value with
      | .role _ _ _ _ member => Span.inside s.span member
      | .implementation d =>
          Span.inside s.span d.rhs.span &&
            match d.prereq with
            | none => true
            | some req => Span.inside s.span req.span &&
                decide (req.span.endByte ≤ d.rhs.span.startByte)
      | .recursive r => Span.inside s.span r.rhs
      | .invocation c => Span.inside s.span c.site && Span.inside c.site c.item.span
      | .enum .. => true

/-- The reference surface grammar retains the specification spelling.
These finite syntax/lexical tests do not query the role resolver. -/
def quoted (s : String) : String := String.singleton '"' ++ s ++ String.singleton '"'

def TextAt (f : File) (span : Span) (text : String) : Bool :=
  (f.text.toUTF8.extract span.startByte span.endByte).data == text.toUTF8.data

def atOffset (outer inner : Span) (prologue body : String) : Bool :=
  inner.startByte == outer.startByte + prologue.utf8ByteSize &&
    inner.endByte == inner.startByte + body.utf8ByteSize

def spelling (h : Head) : String :=
  match h with
  | .named n => n
  | .list b => "(list '" ++ b ++ ")"

def clauseText (c : Clause) : String := "where '" ++ c.binder ++ ": " ++ c.roleName

def operandText : Operand → String
  | .variant ty tag => ty ++ "::" ++ tag
  | .recCall fn a => fn ++ " " ++ toString a

def word (s : String) : Bool :=
  (match s.toList with
  | [] => false
  | a :: as => (a.isAlpha || a == '_') && as.all fun c => c.isAlphanum || c == '_') &&
  !(["_","use","mod","struct","type","enum","error","role","impl","cast","act","where",
    "for","if","else","case","catch","return","let","do","match","while",
    "my","our","pub","lazy","prefix","infix","suffix","nullfix","list","int","str","true","false"] :
      List String).contains s

def SourceSpelling (f : File) (statement : Located Statement) : Bool :=
  let span := statement.span
  match statement.value with
  | .enum n tag => word n && word tag && TextAt f span ("enum " ++ n ++ " = " ++ tag)
  | .role n b r m member =>
      let prologue := "role " ++ n ++ " '" ++ b ++ ":\n    "
      let sig := "our " ++ r ++ "." ++ m ++ ": () -> str"
      word n && word b && word r && word m &&
        TextAt f span (prologue ++ sig) && atOffset span member prologue sig
  | .implementation d =>
      let prologue := "impl " ++ d.roleName ++ " " ++ spelling d.head ++ ":\n    "
      let middle := match d.prereq with
        | none => ""
        | some c => clauseText c.value ++ "\n    "
      let suffix := "our " ++ d.receiverBinder ++ "." ++ d.method ++ " " ++ d.argumentBinder ++ " = "
      let rhs := quoted d.rhs.value
      word d.roleName && word d.receiverBinder && word d.method && word d.argumentBinder &&
      (match d.head with | .named n => word n | .list b => word b) &&
      (match d.prereq with
      | none => true
      | some c => word c.value.binder && word c.value.roleName &&
        atOffset span c.span prologue (clauseText c.value)) &&
      (d.rhs.value.toList.all fun a => a != '"' && a != '\\' && a != '\n' && a != '\r') &&
      TextAt f span (prologue ++ middle ++ suffix ++ rhs) &&
        atOffset span d.rhs.span (prologue ++ middle ++ suffix) rhs
  | .recursive r =>
      let prologue := "my " ++ r.name ++ "(" ++ r.param ++ ": int) = "
      let rhs := "{" ++ r.field ++ ": " ++ r.callee ++ " " ++ r.argument ++ "}"
      word r.name && word r.param && word r.field && word r.callee && word r.argument &&
        TextAt f span (prologue ++ rhs) && atOffset span r.rhs prologue rhs
  | .invocation c =>
      let prologue := "my " ++ c.binding ++ " = "
      let inner := operandText c.item.value
      let body := "[" ++ inner ++ "]." ++ c.method ++ " ()"
      word c.binding && word c.method &&
      (match c.item.value with | .variant n t => word n && word t | .recCall n _ => word n) &&
        TextAt f span (prologue ++ body) && atOffset span c.site prologue body &&
          atOffset c.site c.item.span "[" inner

def OnlyNewlines (f : File) (start stop : Nat) : Bool :=
  ((f.text.toUTF8.extract start stop).data.all fun c => c == 10)

def TextScope (f : File) : Bool :=
  f.statements.all (SourceSpelling f) &&
  (match f.statements.head? with
  | some first => OnlyNewlines f 0 first.span.startByte
  | none => OnlyNewlines f 0 f.text.utf8ByteSize) &&
  ((f.statements.zip (f.statements.drop 1)).all fun (a,b) =>
    decide (a.span.endByte < b.span.startByte) &&
      OnlyNewlines f a.span.endByte b.span.startByte) &&
  (match f.statements.getLast? with
  | some last => OnlyNewlines f last.span.endByte f.text.utf8ByteSize
  | none => true)

def Binds (f : File) (i : Nat) : Statement → Bool
  | .implementation d =>
    (RoleRows f).any (fun (_,r,m) => r == d.roleName && m == d.method) &&
    (match d.head with
    | .named n => (TypeNames f).contains n && d.prereq.isNone
    | .list binder => match d.prereq with
      | none => true
      | some clause => clause.value.binder == binder && (RoleNames f).contains clause.value.roleName) &&
    d.receiverBinder != d.argumentBinder
  | .recursive r => r.name != r.param && r.callee == r.name && r.argument == r.param
  | .invocation c =>
    (RoleRows f).any (fun (_,_,m) => m == c.method) &&
    match c.item.value with
    | .variant ty tag => f.statements.any fun s =>
        match s.value with | .enum n t => n == ty && t == tag | _ => false
    | .recCall name _ => (f.statements.take i).any fun s =>
        match s.value with | .recursive r => r.name == name | _ => false
  | _ => true

def SyntaxScope (f : File) : Prop :=
  (SpanScope f && TextScope f && NameScope f &&
    ((f.statements.zipIdx).all fun (s,i) => Binds f i s.value) &&
    decide ((f.statements.filter fun s => match s.value with
      | .recursive _ => true | _ => false).length ≤ 1) &&
    decide ((f.statements.filter fun s => match s.value with
      | .invocation _ => true | _ => false).length ≤ 1)) = true

instance (f : File) : Decidable (SyntaxScope f) := inferInstanceAs (Decidable (_ = true))

/-- All visible rows, including duplicated heads and nonmatching seats. -/
def registryOrigins (f : File) : List (Impl × Nat) :=
  f.statements.zipIdx.filterMap fun (s,i) => match s.value with
  | .implementation d => some (d,i)
  | _ => none

def LookupImpl (f : File) (ordinal source : Nat) (d : Impl) : Prop :=
  (registryOrigins f)[ordinal]? = some (d,source)

def methodRoles (f : File) (c : Call) : List (Nat × String) :=
  (RoleRows f).filterMap fun (i,n,m) => if m = c.method then some (i,n) else none

def RootRole (f : File) (c : Call) (r : Nat) (n : String) : Prop :=
  methodRoles f c = [(r,n)]

/-- Source identity only: a recursive item points to the return binder.
This does not set that binder equal to the record RHS. -/
def sourceItems (f : File) (o : Operand) : List (Nat ⊕ Nat) :=
  f.statements.zipIdx.filterMap fun (s,i) => match s.value,o with
  | .enum n t, .variant ty tag => if n = ty ∧ t = tag then some (.inl i) else none
  | .recursive r, .recCall n _ => if r.name = n then some (.inr i) else none
  | _, _ => none

def SourceItem (f : File) (o : Operand) (a : Nat ⊕ Nat) : Prop :=
  a ∈ sourceItems f o

def rigidRoster (f : File) (role : String) (item : Nat) : List Nat :=
  match atStmt f item with
  | some (.enum elemName _) =>
      (registryOrigins f).zipIdx.filterMap fun ((d,_),j) =>
        if d.roleName = role ∧ d.head = .named elemName then some j else none
  | _ => []

def RigidCandidate (f : File) (role : String) (item ord : Nat) : Prop :=
  ord ∈ rigidRoster f role item

structure Election where
  rootOrdinal : Nat
  childOrdinal : Option Nat
  deriving DecidableEq, Repr

/-- Pure reference roster, distinct from the runtime checker or its
checked table. Unavailable observations are not a "mismatch" result. -/
inductive Offer where
  | applicable (child : Option Nat)
  | mismatch
  | unsettled
  deriving DecidableEq, Repr

def sourceOffer (f : File) (item : Nat ⊕ Nat) (d : Impl) : Offer :=
  match d.head,d.prereq,item with
  | .named _, _, _ => .mismatch
  | .list _, none, _ => .applicable none
  | .list _, some clause, .inl i =>
    match rigidRoster f clause.value.roleName i with
    | [] => .mismatch
    | [leaf] => .applicable (some leaf)
    | _ => .unsettled
  | .list _, some _, .inr _ => .unsettled

def rootOffers (f : File) (role : String) (item : Nat ⊕ Nat) : List (Nat × Offer) :=
  (registryOrigins f).zipIdx.filterMap fun ((d,_),j) =>
    if d.roleName = role then some (j,sourceOffer f item d) else none

def ListCandidate (f : File) (role : String) (item : Nat ⊕ Nat)
    (ord : Nat) (child : Option Nat) : Prop :=
  (ord,.applicable child) ∈ rootOffers f role item

def ReadRootSeat (f : File) (role : String) (item : Nat ⊕ Nat) (ord : Nat) : Prop :=
  (ord,.unsettled) ∉ rootOffers f role item

/-- Positive independent selection over the complete original list.
The where-on-recursive case stays unsettled, not a K2 diagnosis. -/
def Selects (f : File) (c : Call) (sel : Election) : Prop :=
  match methodRoles f c, sourceItems f c.item.value with
  | [(_,role)], [item] =>
    let offers := rootOffers f role item
    (offers.all fun (_,a) => decide (a ≠ .unsettled)) = true ∧
      offers.filterMap (fun (j,a) => match a with
        | .applicable child => some (⟨j,child⟩ : Election)
        | _ => none) = [sel]
  | _, _ => False

instance (f : File) (c : Call) (s : Election) : Decidable (Selects f c s) := by
  unfold Selects
  split <;> infer_instance

def Ids (f : File) (sel : Election) (d : Dictionary) : Prop :=
  ∃ rootSrc root, LookupImpl f sel.rootOrdinal rootSrc root ∧
    match sel.childOrdinal with
    | none => d = .node (key rootSrc) []
    | some j => ∃ childSrc child, LookupImpl f j childSrc child ∧
        d = .node (key rootSrc) [.node (key childSrc) []]

def HeadOf (f : File) (i : Nat) (raw : Head) (target : Pattern) : Prop :=
  match raw with
  | .named name => ∃ origin, DeclTypeAt f origin name ∧ target = .app (key origin) []
  | .list _ => target = .app listKey [.var (key i)]

def RequirementsOf (f : File) (src : Nat) (d : Impl)
    (requirements : List GeneralDeclarations.Clause) : Prop :=
  match d.prereq with
  | none => requirements = []
  | some clause => ∃ i, DeclRoleAt f i clause.value.roleName ∧
      requirements = [⟨clause.span.startByte,key i,[.var (key src)],[]⟩]

def RegistryRow (f : File) (src : Nat) (d : Impl) (row : Declaration) : Prop :=
  row.id = key src ∧ (∃ r, RoleAt f r d.roleName d.method ∧ row.role = key r) ∧
  (∃ head, HeadOf f src d.head head ∧ row.head = [head]) ∧
  RequirementsOf f src d row.requirements ∧ row.associated = [] ∧ row.outputBinders = []

def WholeRegistry (f : File) (p : FullProblem) : Prop :=
  (registryAt p).length = (registryOrigins f).length ∧
  ∀ j src d, LookupImpl f j src d →
    ∃ row, (registryAt p)[j]? = some row ∧ RegistryRow f src d row

def RootRow (q : Nat) : Equation :=
  ⟨receiverType q,.nominal listKey [.variable (itemType q)]⟩

/-- Equal source label spellings share the same type-level name. -/
def labelKey (name : String) : Nat :=
  name.toUTF8.data.foldl (fun n b => 257 * n + b.toNat + 1) 0

def RecRhsRow (i : Nat) (r : RecBinder) : Equation :=
  ⟨rhsType i,.record (labelKey r.field) (.variable (returned i)) (.primitive .emptyRecord [])⟩

def NamedItemRow (q enumOrigin : Nat) : Equation :=
  ⟨itemType q,.nominal (key enumOrigin) []⟩

def SourceEquation (f : File) (q : Nat) (c : Call) (e : Equation) : Prop :=
  e = RootRow q ∨
    (∃ i, SourceItem f c.item.value (.inl i) ∧ e = NamedItemRow q i) ∨
    ∃ i r, RecAt f i r ∧ e = RecRhsRow i r

def SourceInterval (f : File) (q : Nat) (c : Call) (edge : Nat × Nat) : Prop :=
  (∃ i r, RecAt f i r ∧ edge = (rhsType i,returned i)) ∨
  ∃ i, SourceItem f c.item.value (.inr i) ∧
    (edge = (returned i,itemType q) ∨ edge = (itemType q,returned i))

/-- The source registry, original occurrence and typed root live in
this very full problem. The raw ordinary role interface is exact in
both directions. Return and RHS remain distinct; the two alias edges
transfer the called return slot, not the record RHS. Int annotation
checking is part of the independent source typing stage. -/
def SourceContext (f : File) (q : Nat) (c : Call) (p : FullProblem) : Prop :=
  (∃ roleIndex role, RootRole f c roleIndex role ∧ p.root.demand.role = key roleIndex) ∧
  p.root.occurrence = [q] ∧
  p.root.demand.arguments = [⟨receiverType q,receiverType q,receiverType q⟩] ∧
  p.root.demand.outputs = [] ∧ p.state.retained = [] ∧ WholeRegistry f p ∧
  (rawAt p).normal.ordinary = [] ∧
  (∀ e, e ∈ (rawAt p).equations ↔ SourceEquation f q c e) ∧
  (∀ edge, edge ∈ (rawAt p).normal.intervals ↔ SourceInterval f q c edge)

structure BodyOrigin where
  sourceDecl : Nat
  registryOrdinal : Nat
  rhs : Located String
  deriving DecidableEq, Repr

structure SelectedReport where
  callSite : Span
  dictionary : Dictionary
  rootBody : BodyOrigin
  child : Option (Nat × Span × BodyOrigin)
  writes : List (Nat × Span)

def BodyExact (f : File) (ord : Nat) (b : BodyOrigin) : Prop :=
  ∃ d, LookupImpl f ord b.sourceDecl d ∧ b.registryOrdinal = ord ∧ b.rhs = d.rhs

def ExactSelectedReport (f : File) (c : Call) (sel : Election)
    (d : Dictionary) (r : SelectedReport) : Prop :=
  Selects f c sel ∧ Ids f sel d ∧
  r.callSite = c.site ∧ r.dictionary = d ∧ r.writes = [] ∧
  BodyExact f sel.rootOrdinal r.rootBody ∧
  match sel.childOrdinal with
  | none => r.child = none
  | some j => ∃ parent clause body,
      LookupImpl f sel.rootOrdinal r.rootBody.sourceDecl parent ∧ parent.prereq = some clause ∧
      r.child = some (0,clause.span,body) ∧ BodyExact f j body

inductive CandidateMark where
  | matched
  | mismatch
  | blocked
  deriving DecidableEq, Repr

/-- Finite data. No models, functions, selected dictionary, or truth token.
Root and literal-child mark lists each keep the original ordinal order. -/
structure SurfaceWire where
  rootOrdinal : Nat
  childOrdinal : Option Nat
  receiverRowOrdinal : Nat
  rawAddresses : List Nat
  rootMarks : List (Nat × CandidateMark)
  childMarks : List (Nat × CandidateMark)
  steps : List (Nat × Nat)

/-- A single executable lowering plus the additional finite checker
branch. The existing flat Bool is fixed in the other branch. -/
structure Packet where
  problem : FullProblem
  original : File
  occurrence : Nat

def SamePacket (f : File) (q : Nat) (c : Call) (out : Packet) : Prop :=
  out.original = f ∧ out.occurrence = q ∧ SourceContext f q c out.problem

structure Runner where
  lower : File → Nat → Option Packet
  sourceBranch : Packet → SelectedReport → SurfaceWire → Bool

inductive Report where
  | legacy (old : FlatReport)
  | source (raw : SelectedReport)

inductive Wire where
  | legacy (old : FlatWitness)
  | source (raw : SurfaceWire)

def check (runner : Runner) (out : Packet) : Report → Wire → Bool
  | .legacy r, .legacy w => check_full_flat out.problem r w
  | .source r, .source w => runner.sourceBranch out r w
  | _, _ => false

def VisibleOrdinals (p : FullProblem) (role : Nat) : List Nat :=
  (registryAt p).zipIdx.filterMap fun (decl,i) => if decl.role = role then some i else none

def ReadsProblem (p : FullProblem) (q : Nat) (r : SelectedReport) (w : SurfaceWire) : Prop :=
  (rawAt p).equations[w.receiverRowOrdinal]? = some (RootRow q) ∧
  (∀ k ∈ w.rawAddresses, k < (rawAt p).equations.length) ∧
  w.rootMarks.map Prod.fst = VisibleOrdinals p p.root.demand.role ∧
  ∃ decl, (registryAt p)[w.rootOrdinal]? = some decl ∧
    decl.id = key r.rootBody.sourceDecl ∧ decl.role = p.root.demand.role ∧
    w.rootOrdinal = r.rootBody.registryOrdinal ∧
    match r.child, w.childOrdinal with
    | none, none => decl.requirements = [] ∧ w.childMarks = []
    | some (0,clauseSpan,b), some j => ∃ clause childDecl,
        decl.requirements = [clause] ∧ clause.id = clauseSpan.startByte ∧
        (registryAt p)[j]? = some childDecl ∧ childDecl.role = clause.role ∧
        childDecl.id = key b.sourceDecl ∧ j = b.registryOrdinal ∧
        w.childMarks.map Prod.fst = VisibleOrdinals p clause.role
    | _, _ => False

def RootMarkMeaning (f : File) (role : String) (item : Nat ⊕ Nat)
    (ord : Nat) : CandidateMark → Prop
  | .matched => ∃ child, ListCandidate f role item ord child
  | .mismatch => ReadRootSeat f role item ord ∧ ¬ ∃ child, ListCandidate f role item ord child
  | .blocked => ¬ ReadRootSeat f role item ord

def LeafMarkMeaning (f : File) (role : String) (item ord : Nat) : CandidateMark → Prop
  | .matched => RigidCandidate f role item ord
  | .mismatch => ¬ RigidCandidate f role item ord
  | .blocked => False

def ReadsMarks (f : File) (c : Call) (sel : Election) (w : SurfaceWire) : Prop :=
  ∃ r role item, RootRole f c r role ∧ SourceItem f c.item.value item ∧
    (∀ mark ∈ w.rootMarks, RootMarkMeaning f role item mark.1 mark.2) ∧
    match sel.childOrdinal, item with
    | none, _ => w.childMarks = []
    | some _, .inl i => ∃ src d clause,
        LookupImpl f sel.rootOrdinal src d ∧ d.prereq = some clause ∧
          ∀ mark ∈ w.childMarks, LeafMarkMeaning f clause.value.roleName i mark.1 mark.2
    | some _, .inr _ => False

def SelectsDictionary (f : File) (c : Call) (d : Dictionary) : Prop :=
  ∃ sel, Selects f c sel ∧ Ids f sel d

/-- Fixed, unproved final target. One runner has to handle every file.
Source soundness is a conjunct to establish, not an assumption; an
always-true branch cannot witness the statement by fiat. No universal
acceptance of arbitrary exact reports is claimed. -/
def SurfaceNoFalseRejectionA570 : Prop :=
  ∃ runner : Runner,
    (∀ f q c out r w, SyntaxScope f → CallAt f q c → runner.lower f q = some out →
      check runner out (.source r) (.source w) = true →
      SamePacket f q c out ∧ ReadsProblem out.problem q r w ∧
        ∃ sel, ExactSelectedReport f c sel r.dictionary r ∧ ReadsMarks f c sel w) ∧
    ∀ f q c d, SyntaxScope f → CallAt f q c → SelectsDictionary f c d →
      ∃ out sel r w, runner.lower f q = some out ∧ SamePacket f q c out ∧
        ExactSelectedReport f c sel d r ∧ ReadsProblem out.problem q r w ∧ ReadsMarks f c sel w ∧
        check runner out (.source r) (.source w) = true

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
