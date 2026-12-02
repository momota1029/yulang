import Yulang.GeneralDeclarativeI65I74SurfaceS2Lower576
import Yulang.GeneralDeclarativeI65I74GD1Positive558
import Yulang.GeneralDeclarativeI65I74PreparedDeclarations463

/-!
I-111 S3 frozen source-declaration boundary. Static source events are
not authorizations to replay a resolved child. This stage cannot assume
a selected implementation, a root demand, or an authored frame.
-/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (ParameterKind)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessDeclaredState357 (Current)
open GeneralSourceMetadataBundle291 (SourceBundle)
open PreparedDeclarations463 (CheckedTable)
open GD1FixedGoal557 (PositiveWire LiteralCaptureSupport verifyPositive558)

structure RegistryReceipt where
  source : Nat
  declaration : Declaration
  rhs : Located String
  whereClause : Option (Located Clause)
  certified : Bool

structure WhereSeed where
  registryOrdinal : Nat
  source : Nat
  clauseSpan : Span
  childRoleSource : Nat
  binderKey : Nat
  deriving DecidableEq, Repr

inductive EquationTag
  | receiver
  | enumItem (source : Nat)
  | recursiveRhs (source : Nat)
  deriving DecidableEq, Repr

structure RawEquationSeed where
  ordinal : Nat
  row : Equation
  tag : EquationTag

structure Stage where
  bundle : SourceBundle
  registry : List RegistryReceipt
  whereSeeds : List WhereSeed
  equationSeeds : List RawEquationSeed
  intervals : List (Nat × Nat)

/-- Resolved source arities in this grammar, not an assertion about
nominal unfolding or a generated semantic constructor parameter. -/
def originalConstructorShapes (f : File) : List (Nat × List ParameterKind) :=
  (listKey,[.type]) :: f.statements.zipIdx.filterMap (fun (s,i) =>
    match s.value with
    | .enum .. => some (key i,[])
    | _ => none)

def originalRoleKeys (f : File) : List Nat :=
  f.statements.zipIdx.filterMap (fun (s,i) =>
    match s.value with
    | .role .. => some (key i)
    | _ => none)

structure ExactMetadata (f : File) (s : SourceBundle) : Prop where
  noConstructorDefault : s.declared.fallback = .absent
  sameSnapshot : s.snapshot = s.declared
  constructors : s.declared.rows.map (fun r =>
    (r.key,r.ctor.map (fun c => (c.name,c.parameters)))) =
      (originalConstructorShapes f).map (fun (k,kinds) => (k,some (k,kinds)))
  noGuessedConstructorMode : ∀ r ∈ s.declared.rows, r.classification =
    GeneralSourceMetadataRows291.Class.unclassified
  roleKeys : s.roles.rows.map (·.role) = originalRoleKeys f
  roleSignatures : ∀ r ∈ s.roles.rows, r.arity = 1 ∧ r.outputs = []
  roleFallback : s.roles.fallbackArity = 0

/-- The earlier independent registry judgment is reused without
changing its head or where lowering. The parser-owned body is not typed
or selected merely by recording its actual located source. -/
def OriginalRegistryReceipt (f : File) (i : Nat) (r : RegistryReceipt) : Prop :=
  ∃ d, LookupImpl f i r.source d ∧ RegistryRow f r.source d r.declaration ∧
    r.rhs = d.rhs ∧ r.whereClause = d.prereq

/-- Static where locations prior to any instantiated receiver or child
demand. The source name, binder and full byte span have independent
original witnesses. -/
def OriginalWhereSeed (f : File) (w : WhereSeed) : Prop :=
  ∃ d clause, LookupImpl f w.registryOrdinal w.source d ∧ d.prereq = some clause ∧
    w.clauseSpan = clause.span ∧ DeclRoleAt f w.childRoleSource clause.value.roleName ∧
    d.head = .list clause.value.binder ∧ w.binderKey = key w.source

def OriginalRawEquationSeed (f : File) (q : Nat) (c : Call) (p : TypedPrefix)
    (s : RawEquationSeed) : Prop :=
  p.equations[s.ordinal]? = some s.row ∧
  match s.tag with
  | .receiver => s.row = RootRow q
  | .enumItem i => SourceItem f c.item.value (.inl i) ∧ s.row = NamedItemRow q i
  | .recursiveRhs i => ∃ r, RecAt f i r ∧ s.row = RecRhsRow i r

def canonicalWire (i : Nat) (d : Declaration) : PositiveWire :=
  ⟨i,LiteralCaptureSupport d,List.range d.requirements.length⟩

def certifiedRows (s : Stage) : List Declaration :=
  (s.registry.filter (·.certified)).map (·.declaration)

structure ExactStage (f : File) (q : Nat) (c : Call) (p : TypedPrefix) (s : Stage) : Prop where
  metadata : ExactMetadata f s.bundle
  registryLength : s.registry.length = (registryOrigins f).length
  exactRegistry : ∀ i r, s.registry[i]? = some r → OriginalRegistryReceipt f i r
  bundleDeclarations : s.bundle.declarations = s.registry.map (·.declaration)
  exactCertificateFlags : ∀ i r, s.registry[i]? = some r →
    r.certified = verifyPositive558 s.bundle r.declaration (canonicalWire i r.declaration)
  prepared : ∀ cur : Current, cur.environment.source = s.bundle →
    cur.ordinary = ⟨⟨[],s.intervals⟩,p.equations⟩ →
    ∃ tab : CheckedTable cur, tab.rows = certifiedRows s
  exactWhereSeeds : ∀ w, w ∈ s.whereSeeds ↔ OriginalWhereSeed f w
  whereSeedsNoDuplicate : s.whereSeeds.Nodup
  exactEquationOrder : s.equationSeeds.map (fun a => (a.row,a.ordinal)) = p.equations.zipIdx
  exactEquationSources : ∀ a ∈ s.equationSeeds, OriginalRawEquationSeed f q c p a
  originalIntervals : s.intervals = p.intervals

/-- The portable declaration shell is produced from the same actual S1
and S2 executions. No unique root, ready metadata, selected candidate,
model, or user-supplied check table occurs in the caller premises.

ExactStage records where and equation source seeds before dynamic
readback. C561 output grants, AuthoredBodyFrame and actual child
arguments are not silently packed as already certified source events. -/
def SurfaceS3Goal577 : Prop :=
  ∃ lowerStage : Tape → Option Stage,
    ∀ (f : File) (q : Nat) (c : Call), SyntaxScope f → CallAt f q c →
      ∃ t p s, Emit574.emit f q = some t ∧ ExactTape f q c t ∧
        Lower576.lower t = some p ∧ ExactPrefix f q c t p ∧
        lowerStage t = some s ∧ ExactStage f q c p s

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
