import Yulang.GeneralDeclarativeI65I74G05LateTokenEmitter491
import Yulang.GeneralDeclarativeI65I74G05WireAcceptanceClass490

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

/-- Only the emitted local list may change. Before returning the wire,
the same parsed structural layer and unchanged report comparison are checked. -/
def reifyG05LateReport491 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (emit : G05LocalTokenEmitter491) (receipt : G05SignedReceipt489 n) (claim : G05Report487 n) :
    Option (G05FiniteWitness487 n) := do
  let checked ← recheckG05FixedTape491 p gd pos rel coords permit receipt
  let tokens ← emitG05LocalTokenList491 p emit 0 claim.rows
  if testG05ReplayedReport491 (completeG05FixedTape491 p test (some checked) tokens) claim then
    pure (addG05LocalTokens491 receipt tokens)
  else none

theorem any_constructed_g05_late_report_wire_reuses_the_exact_receipt_and_checks_in_the_old_entry491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {test : G05LocalChecker487}
    {emit : G05LocalTokenEmitter491} {receipt : G05SignedReceipt489 n} {claim : G05Report487 n}
    {wire : G05FiniteWitness487 n}
    (ran : reifyG05LateReport491 p gd pos rel coords permit test emit receipt claim = some wire) :
    eraseG05LocalTokens491 wire = receipt ∧
    checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr claim) (.inr wire) = true := by
  unfold reifyG05LateReport491 at ran
  cases fixed : recheckG05FixedTape491 p gd pos rel coords permit receipt with
  | none => simp [fixed] at ran
  | some checked =>
    cases localData : emitG05LocalTokenList491 p emit 0 claim.rows with
    | none => simp [fixed,localData,Option.bind] at ran
    | some tokens =>
      simp only [fixed,localData,bind,Option.bind] at ran
      split at ran
      · rename_i proved
        have same : addG05LocalTokens491 receipt tokens = wire := Option.some.inj ran
        subst wire
        exact ⟨erasing_g05_attached_tokens_keeps_exactly_the_fixed_receipt491 receipt tokens,
          (existing_g05_tag_equals_two_layer_fixed_tape_replay_on_every_wire_and_report491
            p gd pos rel coords permit test receipt tokens claim).trans (fixed ▸ proved)⟩
      · cases ran

/-- The emitter can replace a prior successful choice, but it never
manufactures a missing structural premise or an unrecognized verdict. -/
theorem late_g05_emitter_reifies_all_and_only_exact_reports_on_any_checked_fixed_tape491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (emit : G05LocalTokenEmitter491) (receipt : G05SignedReceipt489 n) (claim : G05Report487 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (meaning : G05LocalMeaning487)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (protocol : G05ExactLocalProtocol487 test meaning)
    (covers : G05EmitterCoversDecodedVerdicts491 test emit)
    (checked : G05CheckedTape491 n)
    (fixed : recheckG05FixedTape491 p gd pos rel coords permit receipt = some checked) :
    (∃ wire, reifyG05LateReport491 p gd pos rel coords permit test emit receipt claim = some wire) ↔
      G05ExactCandidateReport487 p gd pos rel coords Allowed meaning claim := by
  constructor
  · rintro ⟨wire,produced⟩
    have yes := (any_constructed_g05_late_report_wire_reuses_the_exact_receipt_and_checks_in_the_old_entry491
      produced).2
    exact (verified_g05_report_has_exact_original_coordinates_and_evidence_for_all_fitting_models488
      Allowed scope meaning protocol (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => True.intro) yes).2.1
  · intro exactReport
    obtain ⟨oldTokens,accepted⟩ :=
      (any_checked_fixed_g05_tape_accepts_exactly_the_independently_exact_reports_after_local_reification491
        p gd pos rel coords permit test Allowed meaning scope protocol receipt checked fixed claim).mpr exactReport
    rw [existing_g05_tag_equals_two_layer_fixed_tape_replay_on_every_wire_and_report491,fixed] at accepted
    obtain ⟨computed,bits⟩ := checked
    cases ran : readG05OrderedRows487 p test 0 computed bits oldTokens with
    | none => simp [completeG05FixedTape491,ran,testG05ReplayedReport491,Option.bind] at accepted
    | some actual =>
      have passes : (g05ReportRowsEquivalent488 actual claim.rows &&
          decide (claim.priority = G05PriorityOfRows487 claim.rows)) = true := by
        simpa [completeG05FixedTape491,ran,testG05ReplayedReport491,Option.bind] using accepted
      obtain ⟨fresh,emitted,rechecked⟩ := g05_ordered_local_reemission_preserves_the_exact_assembled_report_for_any_equivalent_claim491
        covers ran (Bool.and_eq_true_iff.mp passes).1
      refine ⟨addG05LocalTokens491 receipt fresh,?_⟩
      have declared : testG05ReplayedReport491
          (completeG05FixedTape491 p test (some (computed,bits)) fresh) claim = true := by
        simpa [completeG05FixedTape491,rechecked,testG05ReplayedReport491,Option.bind] using passes
      simp [reifyG05LateReport491,fixed,emitted,declared,Option.bind]

theorem equivalent_g05_report_rows_emit_exactly_the_same_local_token_list491
    {n : Nat} (p : FullProblem) (emit : G05LocalTokenEmitter491) (offset : Nat)
    (a b : List (G05CandidateRow487 n)) (equiv : g05ReportRowsEquivalent488 a b = true) :
    emitG05LocalTokenList491 p emit offset a = emitG05LocalTokenList491 p emit offset b := by
  induction a generalizing b offset with
  | nil => cases b <;> simp_all [g05ReportRowsEquivalent488]
  | cons first tail ih =>
    cases b with
    | nil => simp [g05ReportRowsEquivalent488] at equiv
    | cons head rest =>
      have equivalence : g05ReportRowEquivalent488 first head = true ∧
          g05ReportRowsEquivalent488 tail rest = true := Bool.and_eq_true_iff.mp equiv
      obtain ⟨h,_⟩ := Bool.and_eq_true_iff.mp equivalence.1
      obtain ⟨ord,mark⟩ := Bool.and_eq_true_iff.mp h
      have same : emitG05OneLocalToken491 p emit offset first =
          emitG05OneLocalToken491 p emit offset head := by
        have identity : first.ordinal = head.ordinal := of_decide_eq_true ord
        have tag : first.mark = head.mark := of_decide_eq_true mark
        simp [emitG05OneLocalToken491,identity,tag]
      simp only [emitG05LocalTokenList491,same,ih (offset+1) rest equivalence.2]

private theorem g05_report_serialization_does_not_change_the_report_comparison491
    {n : Nat} (known : Option (G05Report487 n)) {a b : G05Report487 n}
    (same : G05SameWireReportClass490 a b) :
    testG05ReplayedReport491 known a = testG05ReplayedReport491 known b := by
  obtain ⟨equiv,priority⟩ := same
  have canonicalPriority := equivalent_g05_report_rows_keep_the_same_priority_without_comparing_their_observation_lists488 equiv
  cases known with
  | none => rfl
  | some canonical =>
    apply Bool.eq_iff_iff.mpr
    simp only [testG05ReplayedReport491,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨old,computed⟩
      exact ⟨g05_report_row_equivalence_is_transitive490 old equiv,priority.symm.trans (computed.trans canonicalPriority)⟩
    · rintro ⟨new,computed⟩
      exact ⟨g05_report_row_equivalence_is_transitive490 new (g05_report_row_equivalence_is_symmetric490 equiv),
        priority.trans (computed.trans canonicalPriority.symm)⟩

/-- A mere change of observation serialization does not even change the
emitted wire, regardless of whether this particular receipt can replay. -/
theorem staged_g05_fixed_reification_returns_the_same_wire_on_equivalent_report_serializations491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (emit : G05LocalTokenEmitter491) (receipt : G05SignedReceipt489 n)
    (a b : G05Report487 n) (same : G05SameWireReportClass490 a b) :
    reifyG05LateReport491 p gd pos rel coords permit test emit receipt a =
      reifyG05LateReport491 p gd pos rel coords permit test emit receipt b := by
  unfold reifyG05LateReport491
  rw [equivalent_g05_report_rows_emit_exactly_the_same_local_token_list491 p emit 0 a.rows b.rows same.1]
  cases preflight : recheckG05FixedTape491 p gd pos rel coords permit receipt with
  | none => rfl
  | some stage =>
    cases late : emitG05LocalTokenList491 p emit 0 b.rows with
    | none => rfl
    | some tokens =>
      change (if testG05ReplayedReport491 (completeG05FixedTape491 p test (some stage) tokens) a then
          some (addG05LocalTokens491 receipt tokens) else none) =
        (if testG05ReplayedReport491 (completeG05FixedTape491 p test (some stage) tokens) b then
          some (addG05LocalTokens491 receipt tokens) else none)
      rw [g05_report_serialization_does_not_change_the_report_comparison491 _ same]

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
