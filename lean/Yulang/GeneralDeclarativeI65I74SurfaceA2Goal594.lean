import Yulang.GeneralDeclarativeI65I74SurfaceA2Reference594

/-! I-115 fixed final proposition. The positive reference is source
side; the executable runner, source context, complete reads and fitting
post-write state are conclusions, never caller-supplied premises. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594

open SurfaceA1Goal570 (Span Located Head Operand key listKey receiverType itemType returned rhsType
  labelKey RootRow NamedItemRow RecRhsRow)
open CommonRoleOutermostResolver (Dictionary)
open RetainedFull445 (FullProblem)
open InputCoordinates475 (registryAt rawAt)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeHead320 (Equation Models)
open GeneralNominalCommonBridge (Assignment)

def sourceDict (s : Pick) : Dictionary :=
  .node (key s.root.source)
    (match s.child with | none => [] | some child => [.node (key child.source) []])

/-- Input and output binder names are local to the same declaration;
the output name cannot also be its input name. Executable placement of
raw variables across different calls is a separate lowering obligation. -/
def outBinder (src : Nat) : Nat := (key src) + 1

def literalPattern (f : File) (owner : Nat) : TypePiece → Option Pattern
  | .named n => (enumAtName f n).map (fun i => .app (key i) [])
  | .outVar _ => some (.var (outBinder owner))

def ordinaryPattern (f : File) (owner : Nat) : Head → Option Pattern
  | .named n => (enumAtName f n).map (fun i => .app (key i) [])
  | .list _ => some (.app listKey [.var (key owner)])

def typedWhere (f : File) (a : Entry) (w : Where) :
    Option (GeneralDeclarations.Clause × List GeneralDeclarations.OutputBinder) := do
  let role ← roleAtName f w.role
  let x ← literalPattern f a.source w.expected
  let cs := spanAt a.span (implLead a.declaration) (whereText w)
  let syn := whereOutputSpan a.declaration a.span w
  let eq : GeneralDeclarations.Equation := ⟨syn.startByte,labelKey w.outName,x⟩
  let binder : List GeneralDeclarations.OutputBinder := match w.expected with
    | .named _ => []
    | .outVar _ => [⟨outBinder a.source,cs.startByte,eq.id⟩]
  some (⟨cs.startByte,key role,[.var (key a.source)],[eq]⟩,binder)

/-- Source declaration schema; not a call root test or runtime lowering. -/
def typedDecl (f : File) (a : Entry) : Option GeneralDeclarations.Declaration := do
  let role ← roleAtName f a.declaration.role
  let ordinary ← ordinaryPattern f a.source a.declaration.head
  let assoc ← match a.declaration.output with
    | none => some []
    | some o => do
      let p ← literalPattern f a.source o.rhs
      let loc := outputRhsSpan a.declaration a.span o
      some [⟨loc.startByte,labelKey o.name,p⟩]
  let (clauses,binders) ← match a.declaration.whereClause with
    | none => some ([],[])
    | some w => (typedWhere f a w).map (fun (d,b) => ([d],b))
  some ⟨key a.source,key role,[ordinary],clauses,assoc,binders⟩

def recOf (s : Span) (r : Rec) : SurfaceA1Goal570.RecBinder :=
  let lead := "my " ++ r.name ++ "(" ++ r.param ++ ": int) = "
  let text := "{" ++ r.field ++ ": " ++ r.callee ++ " " ++ r.arg ++ "}"
  ⟨r.name,r.param,spanAt s lead text,r.field,r.callee,r.arg⟩

def OriginRec (f : File) (i : Nat) (r : SurfaceA1Goal570.RecBinder) : Prop :=
  ∃ (hit : Located Stmt) (d : Rec), f.rows[i]? = some hit ∧ hit.value = .recursive d ∧ r = recOf hit.span d

def BaseEq (f : File) (q : Nat) (c : Call) (e : Equation) : Prop :=
  e = RootRow q ∨
  (∃ n tag i, c.operand = .variant n tag ∧ atStmt f i = some (.enum n tag) ∧
    e = NamedItemRow q i) ∨
  (∃ i r, OriginRec f i r ∧ e = RecRhsRow i r)

def BaseInterval (f : File) (q : Nat) (c : Call) (edge : Nat × Nat) : Prop :=
  (∃ i r, OriginRec f i r ∧ edge = (rhsType i, returned i)) ∨
  (∃ i r n a, i < q ∧ OriginRec f i r ∧ c.operand = .recCall n a ∧ r.name = n ∧
    (edge = (returned i,itemType q) ∨ edge = (itemType q,returned i)))

def SourceContext (f : File) (q : Nat) (c : Call) (p : FullProblem) : Prop :=
  (∃ i role, rootRoles f c.method = [(i,role)] ∧ p.root.demand.role = key i) ∧
  p.root.occurrence = [q] ∧
  p.root.demand.arguments = [⟨receiverType q,receiverType q,receiverType q⟩] ∧
  p.root.demand.outputs = [] ∧ p.state.retained = [] ∧
  (registry f).mapM (typedDecl f) = some (registryAt p) ∧
  (rawAt p).normal.ordinary = [] ∧
  (∀ e, e ∈ (rawAt p).equations ↔ BaseEq f q c e) ∧
  (∀ e, e ∈ (rawAt p).normal.intervals ↔ BaseInterval f q c e)

structure Packet where
  original : File
  occurrence : Nat
  problem : FullProblem

def SamePacket (f : File) (q : Nat) (c : Call) (p : Packet) : Prop :=
  p.original = f ∧ p.occurrence = q ∧ SourceContext f q c p.problem

structure Report where
  call : Span
  dict : Dictionary
  rootBody : Span
  childBody : Option Span
  steps : List Step

def ExactSourceReport (f : File) (q : Nat) (c : Call) (s : Pick)
    (a : After) (r : Report) : Prop :=
  SourceAccepted f c s a ∧ r.dict = sourceDict s ∧ r.steps = a.steps ∧
  (∃ anchor, f.rows[q]? = some anchor ∧ r.call = c.span anchor.span) ∧
  r.rootBody = s.root.declaration.rhsSpan s.root.span ∧
  r.childBody = s.child.map (fun x => x.declaration.rhsSpan x.span)

structure Wire where
  receiverEq : Nat
  rootOrd : Nat
  childOrd : Option Nat
  rootMarks : List (Nat × Bool)
  childMarks : List (Nat × Bool)
  writePlaces : List (Nat × WrittenOutput)
  steps : List Step

/-- Reference reads of the whole visible ordinary rosters, including
mismatches; these never consult expected named output terms. -/
def ReadsHeadAndSteps (f : File) (q : Nat) (c : Call) (p : Packet)
    (s : Pick) (a : After) (w : Wire) : Prop :=
  (rawAt p.problem).equations[w.receiverEq]? = some (RootRow q) ∧
  w.rootOrd = s.root.ordinal ∧ w.childOrd = s.child.map Entry.ordinal ∧
  w.rootMarks = rootSeats f s.root.declaration.role ∧
  w.childMarks = (match s.root.declaration.whereClause,c.operand with
    | some cl,.variant n _ => rigidSeats f cl.role n
    | _,_ => []) ∧ w.steps = a.steps

def notOldInputSlot (f : File) (q slot : Nat) : Prop :=
  slot ≠ receiverType q ∧ slot ≠ itemType q ∧
  ∀ i r, OriginRec f i r → slot ≠ returned i ∧ slot ≠ rhsType i

def encodedWrite (f : File) (row : Nat × WrittenOutput) : Option Equation :=
  (enumAtName f row.2.chosenValue).map fun o => ⟨row.1,.nominal (key o) []⟩

/-- The read is after the actual written rows have been appended. A
fitting model is a checked conclusion, not a premise about the input.
The raw pre-write context above never uses these fresh output places. -/
def ReadsPostWrites (f : File) (q : Nat) (p : Packet) (a : After) (w : Wire) : Prop :=
  w.writePlaces.map Prod.snd = a.writes ∧ (w.writePlaces.map Prod.fst).Nodup ∧
  (∀ row ∈ w.writePlaces, notOldInputSlot f q row.1) ∧
  ∃ written : List Equation, w.writePlaces.mapM (encodedWrite f) = some written ∧
    ∃ m : Assignment, Models
      {rawAt p.problem with equations := (rawAt p.problem).equations ++ written} m

structure Runner where
  lower : File → Nat → Option Packet
  check : Packet → Report → Wire → Bool

/-- Fixed first-cycle goal, not a proof or an existing checker.
One runner must service every grammar-in-scope call. Exact source
reads and satisfiable post-writes are required of all positive accepts.
The A direction provides one report, not every choice of wire. -/
def SurfaceNoFalseRejectionA594 : Prop :=
  ∃ runner : Runner,
    (∀ f q c p r w, SyntaxScope f → CallAt f q c → runner.lower f q = some p →
      runner.check p r w = true → SamePacket f q c p ∧
        ∃ s a, ExactSourceReport f q c s a r ∧ ReadsHeadAndSteps f q c p s a w ∧
          ReadsPostWrites f q p a w) ∧
    ∀ f q c s a, SyntaxScope f → CallAt f q c → SourceAccepted f c s a →
      ∃ p r w, runner.lower f q = some p ∧ SamePacket f q c p ∧
        ExactSourceReport f q c s a r ∧ ReadsHeadAndSteps f q c p s a w ∧
        ReadsPostWrites f q p a w ∧ runner.check p r w = true

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
