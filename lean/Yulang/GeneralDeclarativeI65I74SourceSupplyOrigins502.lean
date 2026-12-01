import Yulang.GeneralDeclarativeI65I74G04Entry485
import Yulang.GeneralDeclarativeI65I74G05Goal487
import Yulang.GeneralDeclarativeI65I74G06Goal498

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeLowerKnown321 (Knows)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonRoleOutermostResolver (All₂)
open CandidateTape485
open G06Scope498
open OpenTail414 (exactExpressionHead496)

inductive OriginalRequest502 (s : I72.State) (root : I72.Request) : I72.Request → Prop where
  | root : OriginalRequest502 s root root
  | whereChild : OriginalRequest502 s root parent →
      (frame : AuthoredBodyFrame393 s.core parent) →
      child ∈ frameWhereKids400 frame → OriginalRequest502 s root child

def focusSource502 (p : FullProblem) (q : I72.Request) : FullProblem := ⟨p.state,q⟩

/-- Scope is an independent ledger of source frames and backed rows,
not an oracle returning whether the ordinary dispatcher accepts. -/
structure SourceLedger502 (p : FullProblem) where
  done : Nat → Prop
  backed : Supported p.old.state.core.current.ordinary done
  table : Table
  frames : List (G06OriginalSite498 p)
  tableAttached : Nonempty (Attached p.old.state.core.current.ordinary table)
  released : ∀ pair ∈ table.produced, pair.2 ∈ table.released ↔ done pair.2
  visible : ∀ row, row ∈ GeneralDeclarativeWitnessOrigins350.visible table ↔
    row ∈ (restriction backed).equations

def SourceLedger502.allowed {p : FullProblem} (s : SourceLedger502 p) :
    G06FrameAuthority498 p := fun site => site ∈ s.frames

inductive OriginProbeStep502 where
  | field (label : Nat)
  | variant (label : Nat)
  | primitive (position : Nat)
  | nominal (name position : Nat)

/-- Actual coordinates follow a finite written path. Chasing an ordinary
row here locates a name only: it cannot make a head row independently backed.
No path follows a disjunctive join or an unchecked residual record tail. -/
inductive OriginProbe502 (equations : List Equation) : Expr → List OriginProbeStep502 → Expr → Prop where
  | here : OriginProbe502 equations x [] x
  | chase : (⟨name,expr⟩ : Equation) ∈ equations → OriginProbe502 equations expr path x →
      OriginProbe502 equations (.variable name) path x
  | field : OriginProbe502 equations field path x →
      OriginProbe502 equations (.record label field tail) (.field label :: path) x
  | variant : OriginProbe502 equations field path x →
      OriginProbe502 equations (.variant label field) (.variant label :: path) x
  | primitive : (exactExpressionHead496 (.primitive tag args)).isSome = true →
      args[i]? = some arg → OriginProbe502 equations arg path x →
      OriginProbe502 equations (.primitive tag args) (.primitive i :: path) x
  | nominal : args[i]? = some arg → OriginProbe502 equations arg path x →
      OriginProbe502 equations (.nominal name args) (.nominal name i :: path) x

def KnownClash502 {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) : Prop :=
  let cur := p.old.state.core.current
  ∃ (d : Declaration) (pattern : Pattern) (root : Capture) (head expected : Expr) (path : List OriginProbeStep502),
    OriginalRosterCell485 p key.index (key.ordinal,d) ∧
    d.head[key.headArgument]? = some pattern ∧
    p.old.root.demand.arguments[key.headArgument]? = some root ∧
    captureKey498 root = key.originalArgument ∧
    translate (authoredRegistry cur).constructors
      (interpretation cur.environment.source.snapshot) pattern = some head ∧
    OriginProbe502 [] head path expected ∧
    exactExpressionHead496 expected = some key.expected ∧
    OriginProbe502 cur.ordinary.equations (.variable root.center) path (.variable key.originalSite) ∧
    key.equation ∈ (restriction s.backed).equations ∧
    GeneralDeclarativeLowerKnown321.Alias (restriction s.backed) key.originalSite key.equation.left ∧
    exactExpressionHead496 key.equation.right = some key.found ∧ key.found ≠ key.expected

def HasRigidMatch502 (p : FullProblem) (d : Declaration) : Prop :=
  ∃ capture, All₂ (GeneralDeclarativeI65.DeepHead p.old.state.core capture)
    p.old.root.demand.arguments d.head

def HasCandidateClash502 {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) : Prop :=
  ∃ key : G06ConflictKey498, key.index = i ∧ key.ordinal = ord ∧ KnownClash502 s key

def HasSourceUnknown502 {p : FullProblem} (s : SourceLedger502 p) (d : Declaration) : Prop :=
  ∃ (i : Nat) (arg : Capture) (pat : Pattern) (code : Expr),
    p.old.root.demand.arguments[i]? = some arg ∧ d.head[i]? = some pat ∧
    translate (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) pat = some code ∧
    (exactExpressionHead496 code).isSome = true ∧
    ∀ tag, ¬ Knows (restriction s.backed) arg.lower tag

def LocalVerdict502 {p : FullProblem} (s : SourceLedger502 p) : G05LocalMeaning487 :=
  fun i ord d verdict =>
    OriginalRosterCell485 p i (ord,d) ∧
    match verdict with
    | .rigidMatch => HasRigidMatch502 p d
    | .rigidMismatch => HasCandidateClash502 s i ord
    | .unresolved => HasSourceUnknown502 s d ∧ ¬ HasRigidMatch502 p d ∧
        ¬ HasCandidateClash502 s i ord

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
