import Yulang.GeneralDeclarativeI65I74G08AttachedHeadMeaning518
import Yulang.GeneralDeclarativeI65I74G08OriginalRoster518
import Yulang.GeneralDeclarativeI65I74GuardedSourceClashExact507

set_option maxHeartbeats 27000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 GuardedSourceClash507 readGuardedSourceClash507)
open G06Scope498 (G06ConflictKey498 captureKey498)
open CandidateTape485 (OriginalRosterCell485)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation environment byMode)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open OpenTail414 (exactExpressionHead496 exact_expression_head_is_semantically_tagged496)
open GeneralDictionaryInspectionHeads215 (tag_subtype tagged_equivalent)

abbrev normalizedOriginalCode520 (p : FullProblem) (raw : Pattern) : Option Expr :=
  let cur := p.old.state.core.current
  translate (authoredRegistry cur).constructors (interpretation cur.environment.source.snapshot)
    (normalize raw)

/-- An extra certificate for exactly the outer variant at the directly
written center. A nested clash from an unrelated subexpression does not
suffice. The two tags are read in the same old fitting model. -/
structure OriginalCenterTagClash520 (p : FullProblem) (d : Declaration) (key : G06ConflictKey498) where
  raw : Pattern
  headAt : d.head[key.headArgument]? = some raw
  arg : Capture
  exactArg : p.old.root.demand.arguments[key.headArgument]? = some arg
  fullCapture : captureKey498 arg = key.originalArgument
  sourceOrdinal : Nat
  centerAt : p.old.state.core.current.ordinary.equations[sourceOrdinal]? = some key.equation
  direct : key.originalSite = arg.center ∧ key.equation.left = arg.center
  expected : Nat
  writtenPayload : Expr
  written : normalizedOriginalCode520 p raw = some (.variant expected writtenPayload)
  found : Nat
  observedPayload : Expr
  observed : key.equation.right = .variant found observedPayload
  tags : key.expected = .variant expected ∧ key.found = .variant found
  distinct : expected ≠ found

structure GuardedOuterRival520 {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration) where
  key : G06ConflictKey498
  sameSlot : key.index = i ∧ key.ordinal = ord
  guarded : GuardedSourceClash507 s key
  outer : OriginalCenterTagClash520 p d key

theorem guarded_true_outer_rival_excludes_both_legacy_and_new_whole_plain_in_every_old_fit520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d)) (r : GuardedOuterRival520 s i ord d)
    (m : I72.Model) (fit : Fits p.old.state m) :
    ¬ SourceSupport502.ModelHead502 p m d ∧
      ∀ rows, ¬ Nonempty (PlainCandidateAtOriginalSlot518 p rows ord d) := by
  constructor
  · exact SourceSupport502.guarded_source_clash_refutes_the_same_actual_head_in_every_old_fit507
      (by simpa only [r.sameSlot.1,r.sameSlot.2] using cell) r.guarded m fit
  · rintro rows ⟨whole⟩
    let c := r.outer
    have j : r.key.headArgument < p.old.root.demand.arguments.length := by
      exact (List.getElem?_eq_some_iff.mp c.exactArg).1
    obtain ⟨raw,arg,code,patternAt,argAt,compiled,matchAll⟩ :=
      all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518
        whole.completeHead m fit ⟨_,j⟩
    change whole.frame.decl.head[r.key.headArgument]? = some raw at patternAt
    change p.old.root.demand.arguments[r.key.headArgument]? = some arg at argAt
    rw [whole.exactDecl,c.headAt] at patternAt
    rw [c.exactArg] at argAt
    cases Option.some.inj patternAt
    cases Option.some.inj argAt
    change normalizedOriginalCode520 p c.raw = some code at compiled
    rw [c.written] at compiled
    cases Option.some.inj compiled
    have sourceValue := fit.1.1.2 _ (List.mem_of_getElem? c.centerAt)
    change CommonNominalFullCarrier.Equivalent (m.assignment r.key.equation.left).1
      (GeneralNominalCenteredHeadMatExpressions.value (environment m.assignment) .actual r.key.equation.right) at sourceValue
    rw [c.direct.2,c.observed] at sourceValue
    have a := tagged_equivalent (matchAll .actual)
      (exact_expression_head_is_semantically_tagged496
        (exp:=.variant c.expected c.writtenPayload) (tag:=.variant c.expected) rfl _ .actual)
    have b := tagged_equivalent sourceValue
      (exact_expression_head_is_semantically_tagged496
        (exp:=.variant c.found c.observedPayload) (tag:=.variant c.found) rfl _ .actual)
    change GeneralDictionaryInspectionHeads215.Tagged (m.assignment c.arg.center).1 (.variant c.expected) at a
    exact c.distinct (CommonNominalFullDemand.Head.variant.inj
      (tag_subtype a b (CommonNominalFullCarrier.subtype_refl _)))

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
