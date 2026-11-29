import Yulang.GeneralDeclarativeI65I74G08ExactReadyMixedReport520

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open ResidualScope508 (ReadActualEvents509 ForestCode509)
open GeneralDeclarativeHead320 (environment)
open GeneralNominalCenteredHeadMatExpressions (Expr value)
open GeneralDictionaryInspectionHeads215 (Tagged tag_subtype tagged_equivalent)
open OpenTail414 (exact_expression_head_is_semantically_tagged496)

theorem every_literal_outer_clash_has_its_found_tag_at_the_actual_center_in_any_old_fit520
    {p : FullProblem} {d : GeneralDeclarations.Declaration} {key : G06Scope498.G06ConflictKey498}
    (center : OriginalCenterTagClash520 p d key) (m : I72.Model) (fit : Fits p.old.state m) :
    Tagged (m.assignment center.arg.center).1 (.variant center.found) := by
  have source := fit.1.1.2 _ (List.mem_of_getElem? center.centerAt)
  change CommonNominalFullCarrier.Equivalent (m.assignment key.equation.left).1
    (value (environment m.assignment) .actual key.equation.right) at source
  rw [center.direct.2,center.observed] at source
  exact tagged_equivalent source
    (exact_expression_head_is_semantically_tagged496
      (exp:=.variant center.found center.observedPayload) (tag:=.variant center.found) rfl _ .actual)

theorem any_two_backed_outer_clash_witnesses_at_the_same_original_argument_have_the_same_constructor_tags520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (a b : GuardedOuterRival520 s i ord d) (sameArg : a.key.headArgument = b.key.headArgument)
    (m : I72.Model) (fit : Fits p.old.state m) :
    a.outer.arg = b.outer.arg ∧ a.outer.expected = b.outer.expected ∧ a.outer.found = b.outer.found := by
  have pat := a.outer.headAt
  rw [sameArg] at pat
  have eqPat : a.outer.raw = b.outer.raw := Option.some.inj (pat.symm.trans b.outer.headAt)
  have arg := a.outer.exactArg
  rw [sameArg] at arg
  have exactArg : a.outer.arg = b.outer.arg := Option.some.inj (arg.symm.trans b.outer.exactArg)
  have first := a.outer.written
  rw [eqPat] at first
  have wanted := (Expr.variant.inj (Option.some.inj (first.symm.trans b.outer.written))).1
  have aTag := every_literal_outer_clash_has_its_found_tag_at_the_actual_center_in_any_old_fit520 a.outer m fit
  have bTag := every_literal_outer_clash_has_its_found_tag_at_the_actual_center_in_any_old_fit520 b.outer m fit
  rw [exactArg] at aTag
  exact ⟨exactArg,wanted,CommonNominalFullDemand.Head.variant.inj
    (tag_subtype aTag bTag (CommonNominalFullCarrier.subtype_refl _))⟩

/-- In the ready mixed entry the receipt is consumed only through its
exact roster signs. Keeping the source assessment packets and catalogue
fixed, replacing a valid path witness cannot affect any report bit. -/
theorem ready_mixed_reports_are_unchanged_under_any_two_valid_signed_wires_for_the_same_authority520
    {p : FullProblem} (s : SourceLedger502 p)
    (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool)
    (Authorized : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ o k, allow o k = true ↔ Authorized o k)
    (first second : G05SignedReceipt489 n) {bitsA bitsB}
    (seenA : readOpenSignedRoster519 p gd pos rel coords allow first = some bitsA)
    (seenB : readOpenSignedRoster519 p gd pos rel coords allow second = some bitsB)
    (report : Checker408.Result) (fc : ForestCode509) :
    checkReadyGuardedPlainReport520 s wire children gd pos rel coords allow first report fc =
    checkReadyGuardedPlainReport520 s wire children gd pos rel coords allow second report fc := by
  have same := exact_g05_signed_roster_is_unique_in_original_order489
    (the_open_signed_roster_is_exact_for_every_independent_original_return519
      p gd pos rel coords allow first Authorized law seenA)
    (the_open_signed_roster_is_exact_for_every_independent_original_return519
      p gd pos rel coords allow second Authorized law seenB)
  simp [checkReadyGuardedPlainReport520,checkGuardedOpenPlainReport520,readGuardedOpenPlainBody520,
    electGuardedOpenRoster520,gateOpenRoster519,seenA,seenB,same]

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
