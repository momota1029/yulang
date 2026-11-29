import Yulang.GeneralDeclarativeI65I74G05FixedTapeExact491

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open LiteralVisits473 (Checkpoint)

theorem each_accepted_g05_full_wire_reveals_a_successful_fixed_original_tape_before_local_replay491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {test : G05LocalChecker487}
    {wire : G05FiniteWitness487 n} {r : G05Report487 n}
    (accepted : checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr r) (.inr wire) = true) :
    ∃ fixed : G05CheckedTape491 n,
      recheckG05FixedTape491 p gd pos rel coords permit (eraseG05LocalTokens491 wire) = some fixed ∧
      testG05ReplayedReport491 (completeG05FixedTape491 p test (some fixed) wire.localTokens) r = true := by
  rw [←attaching_the_original_g05_tokens_reconstructs_the_original_wire491 wire,
    existing_g05_tag_equals_two_layer_fixed_tape_replay_on_every_wire_and_report491] at accepted
  cases known : recheckG05FixedTape491 p gd pos rel coords permit (eraseG05LocalTokens491 wire) with
  | none => simp [known,completeG05FixedTape491,testG05ReplayedReport491] at accepted
  | some fixed => exact ⟨fixed,rfl,by simpa only [known] using accepted⟩

/-- A fixed structurally valid tape suffices for every independently exact
report. Only local receipts are reified here; the caller's roots and
authored tape are not replaced by the proof's separate witness. -/
theorem any_checked_fixed_g05_tape_accepts_exactly_the_independently_exact_reports_after_local_reification491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (meaning : G05LocalMeaning487)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (protocol : G05ExactLocalProtocol487 test meaning)
    (receipt : G05SignedReceipt489 n) (checked : G05CheckedTape491 n)
    (ready : recheckG05FixedTape491 p gd pos rel coords permit receipt = some checked)
    (r : G05Report487 n) :
    (∃ tokens, checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test
      (.inr r) (.inr (addG05LocalTokens491 receipt tokens)) = true) ↔
      G05ExactCandidateReport487 p gd pos rel coords Allowed meaning r := by
  constructor
  · rintro ⟨tokens,ran⟩
    exact (verified_g05_report_has_exact_original_coordinates_and_evidence_for_all_fitting_models488
      Allowed scope meaning protocol (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => True.intro) ran).2.1
  · intro exactReport
    obtain ⟨wire,_,accepted⟩ :=
      independently_exact_g05_reports_reify_without_an_observation_order_or_arity_assumption488
        p gd pos rel coords permit test Allowed meaning scope protocol r exactReport
    obtain ⟨other,otherReady,localRan⟩ :=
      each_accepted_g05_full_wire_reveals_a_successful_fixed_original_tape_before_local_replay491 accepted
    have same := two_valid_fixed_g05_tapes_at_the_same_exact_scope_produce_the_same_checked_geometry491
      ready otherReady Allowed scope.1
    refine ⟨wire.localTokens,?_⟩
    rw [existing_g05_tag_equals_two_layer_fixed_tape_replay_on_every_wire_and_report491,ready,same]
    exact localRan

theorem checked_fixed_g05_report_reflects_roots_and_all_original_model_evidence491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {test : G05LocalChecker487}
    {r : G05Report487 n} {receipt : G05SignedReceipt489 n} {tokens : List (Option (List Nat))}
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (meaning : G05LocalMeaning487)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (protocol : G05ExactLocalProtocol487 test meaning) (evidence : G05LocalEvidence487)
    (modelSound : ∀ m : Model, FitsFull p.state m → ∀ i ord d v, meaning i ord d v → evidence m i ord d v)
    (verified : testG05ReplayedReport491
      (completeG05FixedTape491 p test (recheckG05FixedTape491 p gd pos rel coords permit receipt) tokens) r = true) :
    receipt.roots.map Checkpoint.which = coords ∧ G05ExactCandidateReport487 p gd pos rel coords Allowed meaning r ∧
      G05HasOriginalModelEvidence487 p gd pos rel coords Allowed evidence r := by
  have same := existing_g05_tag_equals_two_layer_fixed_tape_replay_on_every_wire_and_report491
    p gd pos rel coords permit test receipt tokens r
  exact verified_g05_report_has_exact_original_coordinates_and_evidence_for_all_fitting_models488
    Allowed scope meaning protocol evidence modelSound (same.trans verified)

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
