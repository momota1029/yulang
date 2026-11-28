import Yulang.GeneralDeclarativeI65I74G05CanonicalBareBuilder491
import Yulang.GeneralDeclarativeI65I74G05LateReportReification491

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

def buildG05StagedWire491 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (emit : G05LocalTokenEmitter491) (claim : G05Report487 n) : Option (G05FiniteWitness487 n) := do
  let receipt ← buildG05BareReceipt491 p gd pos rel coords permit
  reifyG05LateReport491 p gd pos rel coords permit test emit receipt claim

theorem staged_g05_builder_preserves_the_original_finite_receipt_and_unchanged_acceptance491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {test : G05LocalChecker487}
    {emit : G05LocalTokenEmitter491} {claim : G05Report487 n} {wire : G05FiniteWitness487 n}
    (success : buildG05StagedWire491 p gd pos rel coords permit test emit claim = some wire) :
    buildG05BareReceipt491 p gd pos rel coords permit = some (eraseG05LocalTokens491 wire) ∧
      checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr claim) (.inr wire) = true := by
  unfold buildG05StagedWire491 at success
  cases preflight : buildG05BareReceipt491 p gd pos rel coords permit with
  | none => simp [preflight] at success
  | some bare =>
    have late : reifyG05LateReport491 p gd pos rel coords permit test emit bare claim = some wire := by
      simpa [preflight,Option.bind] using success
    obtain ⟨reused,accepted⟩ :=
      any_constructed_g05_late_report_wire_reuses_the_exact_receipt_and_checks_in_the_old_entry491 late
    exact ⟨congrArg some reused.symm,accepted⟩

/-- This constructs a witness for the reported classification with two
separately supplied protocols. It does not synthesize that classification. -/
theorem executable_staged_g05_witness_exists_exactly_for_independently_exact_claims491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (emit : G05LocalTokenEmitter491) (claim : G05Report487 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (meaning : G05LocalMeaning487)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (protocol : G05ExactLocalProtocol487 test meaning)
    (emitter : ∀ i ord d v, meaning i ord d v →
      ∃ fresh, emit i ord d v = some fresh ∧ test i ord d fresh = some v) :
    (∃ wire, buildG05StagedWire491 p gd pos rel coords permit test emit claim = some wire) ↔
      G05ExactCandidateReport487 p gd pos rel coords Allowed meaning claim := by
  constructor
  · rintro ⟨wire,produced⟩
    have accepted := (staged_g05_builder_preserves_the_original_finite_receipt_and_unchanged_acceptance491 produced).2
    exact (verified_g05_report_has_exact_original_coordinates_and_evidence_for_all_fitting_models488
      Allowed scope meaning protocol (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => True.intro) accepted).2.1
  · intro exactReport
    obtain ⟨receipt,produced⟩ :=
      g05_bare_builder_succeeds_under_the_independent_original_visit_inputs_for_every_arity491
        p gd pos rel coords permit Allowed scope
    obtain ⟨checked,fixed⟩ := a_built_g05_bare_receipt_replays_without_any_additional_input491 produced
    have covers := independent_exact_g05_local_protocol_and_emitter_imply_decoded_coverage491 protocol emitter
    obtain ⟨wire,completed⟩ :=
      (late_g05_emitter_reifies_all_and_only_exact_reports_on_any_checked_fixed_tape491
        p gd pos rel coords permit test emit receipt claim Allowed meaning scope protocol covers checked fixed).mpr exactReport
    exact ⟨wire,by simp [buildG05StagedWire491,produced,completed,Option.bind]⟩

theorem staged_g05_witness_is_unchanged_by_equivalent_observation_serialization491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (emit : G05LocalTokenEmitter491) (a b : G05Report487 n) (same : G05SameWireReportClass490 a b) :
    buildG05StagedWire491 p gd pos rel coords permit test emit a =
      buildG05StagedWire491 p gd pos rel coords permit test emit b := by
  unfold buildG05StagedWire491
  cases built : buildG05BareReceipt491 p gd pos rel coords permit with
  | none => rfl
  | some receipt =>
    exact staged_g05_fixed_reification_returns_the_same_wire_on_equivalent_report_serializations491
      p gd pos rel coords permit test emit receipt a b same

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
