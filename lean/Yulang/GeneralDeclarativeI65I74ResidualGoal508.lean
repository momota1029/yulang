import Yulang.GeneralDeclarativeI65I74GuardedSupplyEnvelope507
import Yulang.GeneralDeclarativeI65I74WholeFramePositive507
import Yulang.GeneralDeclarativeCompoundOpenPrefix338
import Yulang.GeneralDeclarativeOpenReceipt339

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400 CandidateTape TapedMatch
  SelectedHeadOrigin395 visible)
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 SourceSupply507)
open CandidateTape485 (OriginalRosterCell485)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarations (Clause)
open GeneralDeclarativeWhere319 (Capture InInterval)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeHead320 (byMode)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeRecordSpine330 (Spine Terminal)
open GeneralDeclarativeCompoundSources338 (Anchored)
open GeneralDeclarativeRecordResidual323 (withTail)
open GeneralDeclarativeOrderedRecord326 (order)
open GeneralDeclarativeExactDelete337 (subtract)
open CommonRoleCanonicalRows (Row capture)
open CommonRoleOutermostResolver (All₂ Dictionary Tree)
open GeneralDeclarativeDemand320 (Bounds WhereArg WhereMeaning)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonNominalFullCarrier (Equivalent)
open Checker408 (Result)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)

local instance : DecidableEq Expr := fun a b =>
  decidable_of_iff (eqExpr a b = true) (eq_expr a b)

inductive HeadFields508 : Pattern → Row Pattern → Nat → Prop where
  | tail (n : Nat) : HeadFields508 (.var n) [] n
  | field {tail fields binder} (k : Nat) (payload : Pattern)
      (more : HeadFields508 tail fields binder) :
      HeadFields508 (.record k payload tail) ((k,payload)::fields) binder

/-- Opaque means this particular authored RHS was not expanded. It is
not a negative statement that no more source evidence can later exist. -/
inductive EndView508 where
  | exact
  | width
  | opaque (expression : Expr)
  deriving DecidableEq

def authoredEnd508 : Expr → EndView508
  | .primitive .exactEmpty [] => .exact
  | .primitive .emptyRecord [] => .width
  | other => .opaque other

inductive AuthoredEndpoint508 {p : FullProblem} (s : SourceLedger502 p)
    : Nat → Row Expr → Expr → Prop where
  | known {name rows ending} :
      Spine (restriction s.backed) name rows ending →
      AuthoredEndpoint508 s name rows ending
  | front {name rows ending} :
      Anchored (restriction s.backed) name (withTail rows ending) →
      ¬ Terminal ending →
      AuthoredEndpoint508 s name rows ending
  | through {name front rest ending next} :
      Anchored (restriction s.backed) name (withTail front (.variable next)) →
      AuthoredEndpoint508 s next rest ending →
      AuthoredEndpoint508 s name (front ++ rest) ending

structure EndpointShape508 where
  rows : Row Expr
  ending : Expr
  fields : Row Expr
  deriving DecidableEq

def EndpointShape508.remainder (e : EndpointShape508) (labels : List Nat) :
    Option (Row Expr × EndView508) :=
  match authoredEnd508 e.ending with
  | .opaque _ => none
  | endTag => some (capture labels e.rows,endTag)

structure OriginalResidualSite508 (p : FullProblem) where
  frame : AuthoredBodyFrame393 p.old.state.core p.old.root
  index : Nat
  roster : OriginalRosterCell485 p index (frame.ordinal,frame.decl)
  headArgument : Nat
  headPattern : Pattern
  headAt : frame.decl.head[headArgument]? = some headPattern
  input : Capture
  inputAt : p.old.root.demand.arguments[headArgument]? = some input
  written : Row Pattern
  binder : Nat
  decomposition : HeadFields508 (normalize headPattern) written binder
  nonempty : written ≠ []
  distinct : (written.map Prod.fst).Nodup

def OriginalResidualSite508.labels {p : FullProblem} (a : OriginalResidualSite508 p) : List Nat :=
  a.written.map Prod.fst

structure ResidualInputs508 {p : FullProblem} (s : SourceLedger502 p)
    (a : OriginalResidualSite508 p) (lo hi : EndpointShape508) : Prop where
  bounds : Bounds p.old.state.core.current.ordinary a.input
  lower : AuthoredEndpoint508 s a.input.lower lo.rows lo.ending
  upper : AuthoredEndpoint508 s a.input.upper hi.rows hi.ending
  orderedLower : order (CommonRoleCanonicalRows.normalize lo.rows) a.labels = some lo.fields
  orderedUpper : order (CommonRoleCanonicalRows.normalize hi.rows) a.labels = some hi.fields

structure OriginalResidualUse508 {p : FullProblem} (a : OriginalResidualSite508 p) where
  clauseIndex : Nat
  clause : Clause
  clauseAt : a.frame.decl.requirements[clauseIndex]? = some clause
  argumentIndex : Nat
  pattern : Pattern
  patternAt : clause.arguments[argumentIndex]? = some pattern
  usesBinder : a.binder ∈ (normalize pattern).variables
  child : I72.Request
  childAt : (frameWhereKids400 a.frame)[clauseIndex]? = some child
  childArgument : Capture
  argumentAt : child.demand.arguments[argumentIndex]? = some childArgument

/-- The already used child name must have independently backed rows
at exactly these three slots. A value-side deletion alone, especially
at an opaque endpoint, does not allocate or authorize this name. -/
def OriginalNamedSubtraction508 {p : FullProblem} (s : SourceLedger502 p)
    (a : OriginalResidualSite508 p) (lo hi : EndpointShape508) : Prop :=
  ∀ mode : Mode, ∃ rows ending selected,
    (match mode with
      | .lower => rows = lo.rows ∧ ending = lo.ending
      | .actual => True
      | .upper => rows = hi.rows ∧ ending = hi.ending) ∧
    Spine (restriction s.backed) (byMode a.input mode) rows ending ∧
    order (CommonRoleCanonicalRows.normalize rows) a.labels = some selected ∧
    Anchored (restriction s.backed) (byMode a.input mode)
      (withTail selected (.variable (byMode (a.frame.names.input a.binder) mode))) ∧
    Anchored (restriction s.backed) (byMode (a.frame.names.input a.binder) mode)
      (withTail (capture a.labels rows) ending)

structure SelectedEvent508 {p : FullProblem} {q : I72.Request} (e : Event p.old.state q) where
  tape : CandidateTape p.old.state.core q (visible p.old.state.core q)
  picked : TapedMatch p.old.state.core q tape e.frame.decl
  origin : SelectedHeadOrigin395 (row := e.frame.decl) tape
  ordinal : origin.rawOrdinal = e.frame.ordinal
  head : origin.pick.head = e.head
  node : GeneralNode e
  safeRaw : ¬ RootCycle p.old.state q

mutual
inductive OriginalSelectedTree508 (p : FullProblem) : I72.Request → Dictionary → Type where
  | node (e : Event p.old.state q) (selected : SelectedEvent508 (p := p) e)
      (kids : OriginalSelectedForest508 p e.kids ds) :
      OriginalSelectedTree508 p q (.node e.frame.decl.id ds)

inductive OriginalSelectedForest508 (p : FullProblem) : List I72.Request → List Dictionary → Type where
  | nil : OriginalSelectedForest508 p [] []
  | cons : OriginalSelectedTree508 p q d → OriginalSelectedForest508 p qs ds →
      OriginalSelectedForest508 p (q::qs) (d::ds)
end

def OriginalSelectedTree508.frame {p q d} (t : OriginalSelectedTree508 p q d) :
    AuthoredBodyFrame393 p.old.state.core q :=
  match t with | .node event _ _ => event.frame

mutual
def exactTreeWrites508 {p q d} : OriginalSelectedTree508 p q d → List Check408.Write
  | .node e _ kids => Check408.encodedEventWrites e ++ exactForestWrites508 kids

def exactForestWrites508 {p qs ds} : OriginalSelectedForest508 p qs ds → List Check408.Write
  | .nil => []
  | .cons head tail => exactTreeWrites508 head ++ exactForestWrites508 tail
end

structure G07Key508 where
  parent : List Nat
  index : Nat
  authoredOrdinal : Nat
  argument : Nat
  original : Nat × Nat × Nat
  binder : Nat
  captured : Nat × Nat × Nat
  removed : List Nat
  deriving DecidableEq

def OriginalResidualSite508.key {p : FullProblem} (a : OriginalResidualSite508 p) : G07Key508 :=
  ⟨p.old.root.occurrence,a.index,a.frame.ordinal,a.headArgument,G06Scope498.captureKey498 a.input,
   a.binder,G06Scope498.captureKey498 (a.frame.names.input a.binder),a.labels⟩

structure G07ValueKey508 where
  parent : List Nat
  index : Nat
  authoredOrdinal : Nat
  argument : Nat
  original : Nat × Nat × Nat
  binder : Nat
  removed : List Nat
  deriving DecidableEq

def OriginalResidualSite508.valueKey {p : FullProblem} (a : OriginalResidualSite508 p) : G07ValueKey508 :=
  ⟨p.old.root.occurrence,a.index,a.frame.ordinal,a.headArgument,G06Scope498.captureKey498 a.input,
    a.binder,a.labels⟩

structure G07UseKey508 where
  clauseOrdinal : Nat
  clauseId : Nat
  argumentOrdinal : Nat
  child : List Nat
  actualChildArgument : Nat × Nat × Nat
  deriving DecidableEq

def OriginalResidualUse508.key {p : FullProblem} {a : OriginalResidualSite508 p}
    (u : OriginalResidualUse508 a) : G07UseKey508 :=
  ⟨u.clauseIndex,u.clause.id,u.argumentIndex,u.child.occurrence,G06Scope498.captureKey498 u.childArgument⟩

inductive G07Report508 where
  | rawRoot
  | values (key : G07ValueKey508) (lo hi : EndpointShape508)
  | selected (key : G07Key508) (lo hi : EndpointShape508) (atUse : G07UseKey508) (selectedReport : Result)

structure G07Wire508 where
  locators : List Nat
  sourceRows : List Nat
  orderedTree : List Nat

def G07WhereInputs508 {p : FullProblem} {a : OriginalResidualSite508 p} (u : OriginalResidualUse508 a) : Prop :=
  let c := p.old.state.core.current
  All₂ (WhereArg c.ordinary (authoredRegistry c).constructors
    (interpretation c.environment.source.snapshot) a.frame.names.input)
      u.child.demand.arguments u.clause.arguments

def ExactResidualReport508 (p : FullProblem) (s : SourceLedger502 p) : G07Report508 → Prop
  | .rawRoot => RootCycle p.old.state p.old.root
  | .values k lo hi => ¬ RootCycle p.old.state p.old.root ∧
    ∃ a : OriginalResidualSite508 p, a.valueKey = k ∧ ResidualInputs508 s a lo hi
  | .selected k lo hi useKey r => ¬ RootCycle p.old.state p.old.root ∧
    ∃ (a : OriginalResidualSite508 p) (u : OriginalResidualUse508 a) (d : Dictionary)
      (tree : OriginalSelectedTree508 p p.old.root d),
      a.key = k ∧ u.key = useKey ∧ tree.frame = a.frame ∧
      r.tree = GeneralDeclarativeWitnessTree349.dictionaryTree d ∧ r.verdict = .selected d ∧
      r.writes = exactTreeWrites508 tree ∧
      ResidualInputs508 s a lo hi ∧ OriginalNamedSubtraction508 s a lo hi ∧ G07WhereInputs508 u

def OriginalValuesMeaning508 {p : FullProblem} (m : I72.Model) (a : OriginalResidualSite508 p)
    (lo hi : EndpointShape508) : Prop :=
  let v := GeneralDeclarativeCompoundOpenPrefix338.residuals a.labels m.assignment a.input
  let interp := GeneralDeclarativeEndpointRecord336.interp m.assignment
  InInterval v.1 v.2.2 v.2.1 ∧
  Equivalent v.1 (subtract a.labels (interp (withTail lo.rows lo.ending))) ∧
  Equivalent v.2.2 (subtract a.labels (interp (withTail hi.rows hi.ending))) ∧
  (∀ fields ending, lo.remainder a.labels = some (fields,ending) → Equivalent v.1 (interp (withTail fields lo.ending))) ∧
  (∀ fields ending, hi.remainder a.labels = some (fields,ending) → Equivalent v.2.2 (interp (withTail fields hi.ending)))

def ExactResidualEvidence508 (p : FullProblem) (s : SourceLedger502 p) (m : I72.Model) :
    G07Report508 → Prop
  | .rawRoot => RootCycle p.old.state p.old.root
  | .values k lo hi => ∃ a : OriginalResidualSite508 p,
      a.valueKey = k ∧ ResidualInputs508 s a lo hi ∧ OriginalValuesMeaning508 m a lo hi
  | .selected k lo hi useKey r =>
    ∃ (a : OriginalResidualSite508 p) (u : OriginalResidualUse508 a) (d : Dictionary)
      (tree : OriginalSelectedTree508 p p.old.root d),
      a.key = k ∧ u.key = useKey ∧ tree.frame = a.frame ∧
      r.tree = GeneralDeclarativeWitnessTree349.dictionaryTree d ∧ r.verdict = .selected d ∧
      r.writes = exactTreeWrites508 tree ∧
      OriginalValuesMeaning508 m a lo hi ∧
      (∀ mode : Mode, Equivalent (m.assignment (byMode (a.frame.names.input a.binder) mode)).1
        (subtract a.labels (m.assignment (byMode a.input mode)).1)) ∧
      (let c := p.old.state.core.current
       All₂ (WhereMeaning (authoredRegistry c).constructors
         (interpretation c.environment.source.snapshot) a.frame.names.input m.assignment)
        u.child.demand.arguments u.clause.arguments) ∧
      DictionaryEvidence p.old.state m p.old.root d

/-- Frozen G07 target from C443 and I-103. All-snapshot acceptance and all-fit
semantics are separate. Neither an old selected report nor a checker is part
of the independent input meaning. No conclusion is asserted here. -/
def G07Goal : Prop :=
  SourceSupply507 → ∀ p : FullProblem,
    ∃ check : SourceLedger502 p → Sum Flat481.FlatReport G07Report508 →
        Sum Flat481.FlatWitness G07Wire508 → Bool,
      (∀ s r w, check s (.inl r) (.inl w) = Flat481.check_full_flat p r w) ∧
      (∀ s r g w v, check s (.inl r) (.inr v) = false ∧ check s (.inr g) (.inl w) = false) ∧
      (∀ s, (∃ w, check s (.inr .rawRoot) (.inr w) = true) ↔ RootCycle p.old.state p.old.root) ∧
      (∀ s r w, RootCycle p.old.state p.old.root → r ≠ .rawRoot → check s (.inr r) (.inr w) = false) ∧
      ∀ s r,
        (∀ w, check s (.inr r) (.inr w) = true →
          ExactResidualReport508 p s r ∧ ∀ m, FitsFull p.state m → ExactResidualEvidence508 p s m r) ∧
        (ExactResidualReport508 p s r → ∃ w, check s (.inr r) (.inr w) = true)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
