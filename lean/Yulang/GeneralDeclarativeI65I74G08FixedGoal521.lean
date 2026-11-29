import Yulang.GeneralDeclarativeI65I74SourceSupply521
import Yulang.GeneralDeclarativeI65I74G08PairedSourceEpoch520
import Yulang.GeneralDeclarativeI65I74G08SupportedLocalReport517

set_option maxHeartbeats 25000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceSupply521 SourceLedger502)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (Origin AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarativeHead320 (Equation byMode)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativePriority321 (RootRecurs)
open GeneralDeclarativeWitnessDeclaredState357 (observed)
open GeneralDeclarativeWitnessConstructorModes357 (Use)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralNominalMaterialization (Mode)
open CommonNominalFullCarrier (Equivalent variant)
open CandidateTape485 (OriginalRosterCell485)
open PlainMerged416 (variantRow416 originX6)
open ResidualScope508 (BuiltForest509 appendExactRows509)

/-- The physical declaration ordinal is inside the existing plain
report. This additional address belongs to the actual visible list. -/
structure G08PlainReport521 where
  visible : Nat
  localReport : LocalPlainWholeReport517

structure G08NominalReport521 where
  visible : Nat
  raw : Nat
  argument : Nat
  occurrence : List Nat
  tag : Nat
  name : Nat
  centers : List (Nat × Nat)

/-- A whole payload in the ordinary source is independent of how many
arms produced its final value or whether their normalization left a
literal join row. Lower/upper provide independent head authority;
the middle row only ties the existing actual source coordinate. -/
structure G08PlainSource521 (p : FullProblem) (s : SourceLedger502 p) (r : G08PlainReport521) where
  decl : Declaration
  seat : OriginalRosterCell485 p r.visible (r.localReport.declaration,decl)
  written : PlainTagTree517
  headAt : decl.head[r.localReport.argument]? = some (authoredPlainTagTree517 r.localReport.tag written)
  several : 2 ≤ written.binders.length
  arg : Capture
  actual : p.old.root.demand.arguments[r.localReport.argument]? = some arg
  whole : Capture
  origin : Origin
  originPresent : origin ∈ p.old.state.core.origins
  originalCenter : origin.slot = arg.center
  endpoint : origin.endpoint = originX6 r.localReport.tag whole.center
  issuer : origin.issuer = r.localReport.issuer
  lower : variantRow416 arg.lower r.localReport.tag whole.lower ∈ (restriction s.backed).equations
  center : variantRow416 arg.center r.localReport.tag whole.center ∈ p.old.state.core.current.ordinary.equations
  upper : variantRow416 arg.upper r.localReport.tag whole.upper ∈ (restriction s.backed).equations
  copies : r.localReport.copies = writtenCopies517 written whole
  rawSafe : ¬ RootRecurs p.old.state.core.current.ordinary p.old.root.demand

/-- The approved named exception is the written same-covariant unary
constructor group of two distinct binders. It requires original
authored observations, not synthetic ordinary equations or a proof
that only one declaration is visible. The scope is not point-only. -/
structure G08NominalSource521 (p : FullProblem) (r : G08NominalReport521) where
  decl : Declaration
  seat : OriginalRosterCell485 p r.visible (r.raw,decl)
  request : r.occurrence = p.old.root.occurrence
  written : Pattern
  headAt : decl.head[r.argument]? = some written
  firstBinder : Nat
  lastBinder : Nat
  distinct : firstBinder ≠ lastBinder
  normalized : normalize written =
    .variant r.tag (.join (.app r.name [.var firstBinder]) (.app r.name [.var lastBinder]))
  use : Use p.old.state.core.current.environment r.name 1
  covariantMode : use.mode = .declared [⟨.value,.covariant⟩]
  arg : Capture
  actual : p.old.root.demand.arguments[r.argument]? = some arg
  whole : Capture
  lower : observed arg.lower r.tag r.name whole.lower ∈ p.old.state.core.current.visible
  center : observed arg.center r.tag r.name whole.center ∈ p.old.state.core.current.visible
  upper : observed arg.upper r.tag r.name whole.upper ∈ p.old.state.core.current.visible
  copies : r.centers = [(firstBinder,whole.center),(lastBinder,whole.center)]
  rawSafe : ¬ RootRecurs p.old.state.core.current.ordinary p.old.root.demand

def G08PlainMeaning521 {p : FullProblem} {s : SourceLedger502 p} {r : G08PlainReport521}
    (j : G08PlainSource521 p s r) (m : I72.Model) : Prop :=
  (∀ mode : Mode, Equivalent (m.assignment (byMode j.arg mode)).1
    (variant r.localReport.tag (m.assignment (byMode j.whole mode)).1)) ∧
  (∀ binder capture, (binder,capture) ∈ r.localReport.copies → capture = literalWholeCaptureWord517 j.whole)

def G08NominalMeaning521 {p : FullProblem} {r : G08NominalReport521}
    (j : G08NominalSource521 p r) (m : I72.Model) : Prop :=
  (∀ mode : Mode, ∃ view : GeneralDeclarativeWitnessDeclaredState357.Value,
    m.authoredValues (byMode j.arg mode) = some view ∧ view.tag = r.tag ∧ view.name = r.name ∧
      view.arguments = [.inl (m.assignment (byMode j.whole mode)).1]) ∧
  (∀ binder center, (binder,center) ∈ r.centers → center = j.whole.center)

def G08PlainAttached521 {p : FullProblem} {s : SourceLedger502 p} {r : G08PlainReport521}
    (j : G08PlainSource521 p s r) (f : AuthoredBodyFrame393 p.old.state.core p.old.root) : Prop :=
  f.ordinal = r.localReport.declaration ∧ f.decl = j.decl ∧
    ∀ x ∈ j.written.binders, f.input x = j.whole

/-- A named backend frame has original prepared binder-specific ends.
Their centres must agree with the whole. Do not replace those ends
by the nominal source point, even when that source is a point. -/
def G08NominalAttached521 {p : FullProblem} {r : G08NominalReport521}
    (j : G08NominalSource521 p r) (f : AuthoredBodyFrame393 p.old.state.core p.old.root) : Prop :=
  f.ordinal = r.raw ∧ f.decl = j.decl ∧
    ∀ binder center, (binder,center) ∈ r.centers → (f.input binder).center = center

def G08LiteralAttachment521 {p : FullProblem} (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (b : LiteralG08Body518 p.old.state p.old.root) (forest : BuiltForest509 p b.kids) : Prop :=
  b.kids = frameWhereKids400 f ∧
  (∀ i : Fin p.old.root.demand.outputs.length,
    b.writes[i.val]? = some
      ⟨p.old.root.occurrence,f.ordinal,i.val,p.old.root.demand.outputs[i],
        (b.outputs i).body,Check408.encodeRhs (b.outputs i).rhs⟩) ∧
  (∀ m : I72.Model, FitsFull (appendExactRows509 p (literalPlainRootRows518 b forest)).state m →
    FitsFull p.state m ∧ ∀ row ∈ literalPlainRootRows518 b forest, row.Means m)

/-- Frozen I-105 G08 / spec §6.3. The two finite checking contracts are
local to actually written groups. Missing evidence cannot be relabelled
as a diagnostic of the whole demand. The last two clauses preserve
an already supplied original body and Where forest; G05/G09 own the
independent candidate priorities/election and sibling stability. -/
def G08Goal : Prop :=
  SourceSupply521 →
  ∀ (p : FullProblem) (s : SourceLedger502 p),
    ∃ (plain : G08PlainReport521 → List Nat → Bool) (nominal : G08NominalReport521 → List Nat → Bool),
    (∀ r w, plain r w = true → Nonempty (G08PlainSource521 p s r)) ∧
    (∀ r, Nonempty (G08PlainSource521 p s r) → ∃ w, plain r w = true) ∧
    (∀ r w, nominal r w = true → Nonempty (G08NominalSource521 p r)) ∧
    (∀ r, Nonempty (G08NominalSource521 p r) → ∃ w, nominal r w = true) ∧
    (∀ r (j : G08PlainSource521 p s r) m, Fits p.old.state m → G08PlainMeaning521 j m) ∧
    (∀ r (j : G08NominalSource521 p r) m, Fits p.old.state m → G08NominalMeaning521 j m) ∧
    (∀ r (j : G08PlainSource521 p s r) (b : LiteralG08Body518 p.old.state p.old.root),
      G08PlainAttached521 j b.frame →
      ∀ forest : BuiltForest509 p b.kids, G08LiteralAttachment521 b.frame b forest) ∧
    (∀ r (j : G08NominalSource521 p r) (b : LiteralG08Body518 p.old.state p.old.root),
      G08NominalAttached521 j b.frame →
      ∀ forest : BuiltForest509 p b.kids, G08LiteralAttachment521 b.frame b forest)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
