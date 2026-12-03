import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OnePrepEntry612
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoutedExamples611

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Routed611 PreHead DemandGate

/-- Observe only after the public original-byte preparation selected
an actual entry. A malformed file supplies no Prepared artifact. -/
def observeOriginalFile (b : ByteArray) (q : Nat) : Option RootObservation :=
  (readPreparedEntry b q).map (fun e => observeUsing e.before q)

theorem on_the_original_file_success_recovers_both_physical_observations
    {b : ByteArray} {q : Nat} {obs : RootObservation}
    (result : observeOriginalFile b q = some obs) :
    obs.root = readOriginalDemandRoot b q ∧ obs.field = readField b q ∧
      decisionFromObservation obs = checkRoot b q := by
  obtain ⟨entry,read,same⟩ := Option.map_eq_some_iff.mp result
  have ready := (read_prepared_entry_recovers_its_written_call_and_singleton_roster read).2.2
  subst obs
  exact ⟨shared_root_observation_projects_to_the_actual_original_root ready,
    shared_field_observation_projects_to_the_actual_original_field ready,
    shared_decision_runs_the_same_finite_cover_check ready⟩

theorem a_missing_root_is_failure_not_an_absent_demand (obs : RootObservation)
    (failure : obs.root = none) : coverFromObservation obs = none := by
  simp [coverFromObservation,failure]

theorem a_successfully_observed_no_demand_is_not_a_failed_read (obs : RootObservation)
    (absent : obs.root = some none) : coverFromObservation obs = some none := by
  simp [coverFromObservation,absent]

theorem once_a_demand_is_observed_a_missing_field_read_is_failure
    (obs : RootObservation) (d : Demand) (h : OuterRead)
    (root : obs.root = some (some (d,h))) (failure : obs.field = none) :
    coverFromObservation obs = none := by
  simp [coverFromObservation,root,failure]

theorem a_reached_demand_with_no_field_step_has_a_false_cover_edge
    (obs : RootObservation) (d : Demand) (h : OuterRead)
    (root : obs.root = some (some (d,h))) (noStep : obs.field = some none) :
    coverFromObservation obs = some (some false) := by
  simp [coverFromObservation,root,noStep]

theorem a_reached_genuine_field_is_passed_as_a_true_cover_edge
    (obs : RootObservation) (d : Demand) (h : OuterRead) (step : Payload.Step)
    (root : obs.root = some (some (d,h))) (actual : obs.field = some (some step)) :
    coverFromObservation obs = some (some true) := by
  simp [coverFromObservation,root,actual]

theorem once_prepared_physical_refuses_report_only_transfer_at_a_second_occurrence
    {b : ByteArray} {q q' : Nat} {r : Report} {w w' : I116.FileWire}
    (different : q ≠ q') (genuine : checkPhysicalOnce b q r w = true) :
    checkPhysicalOnce b q' r w' = false := by
  rw [once_prepared_physical_check_is_observationally_identical] at genuine ⊢
  exact routed_physical_refuses_cross_occurrence_report_reuse different genuine

theorem once_prepared_legacy_also_refuses_report_only_transfer_at_a_second_occurrence
    {b : ByteArray} {q q' : Nat} {r : Report} {w w' : I116.FileWire}
    (different : q ≠ q') (genuine : checkLegacyOnce b q r w = true) :
    checkLegacyOnce b q' r w' = false := by
  rw [once_prepared_legacy_check_is_observationally_identical] at genuine ⊢
  exact routed_legacy_bytes_also_refuse_cross_occurrence_report_reuse different genuine

/-- The batched guard imports the original source-side decision and
the same full stop/fallback observable, not just its Boolean. -/
theorem authentic_preparation_keeps_the_full_scoped_k2_source_evidence
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : AuthoredFile b f) (call : CallAt f q c) :
    ∃ p ss obs flag result, rosterOriginal b q = some (p,ss) ∧
      ExactOriginalRoster b f q c p ss ∧ observeUsing p q = obs ∧
      decisionFromObservation obs = some flag ∧ onePreparedGuard p q = some result ∧
      ∃ reached, obs.root = some reached ∧ ExactGuardedOutcome b f q c p ss reached flag result := by
  obtain ⟨p,ss,reached,flag,result,ready,exact,root,bit,stop,good⟩ :=
    original_file_root_gate_precedes_the_ordinary_first_probe b f q c auth call
  exact ⟨p,ss,observeUsing p q,flag,result,ready,exact,rfl,
    (shared_decision_runs_the_same_finite_cover_check ready).trans bit,
    (preparing_once_preserves_k2_stop_payload_and_fallback_trace ready).trans stop,
    reached,(shared_root_observation_projects_to_the_actual_original_root ready).trans root,good⟩

namespace Examples
open SurfaceA2Goal594.Actual

def HasOncePreparedClaim (f : File) (q : Nat) : Prop :=
  ∃ r w, checkPhysicalOnce f.text.toByteArray q r w = true

private theorem transport_routed_actual_example {f : File} {q : Nat}
    (h : Routed611.Examples.HasRoutedClaim f q) : HasOncePreparedClaim f q := by
  obtain ⟨r,w,ok⟩ := h
  exact ⟨r,w,(once_prepared_physical_check_is_observationally_identical ..).trans ok⟩

theorem once_prepared_proof_applies_to_actual_zero_one_and_two_write_originals :
    HasOncePreparedClaim keepsRec 11 ∧ HasOncePreparedClaim Childless.Examples.actualDirect609 4 ∧
    HasOncePreparedClaim positive 11 ∧ HasOncePreparedClaim releaseStone 11 := by
  obtain ⟨a,b,c,d⟩ := Routed611.Examples.routed_proof_applies_to_original_zero_one_and_two_write_examples
  exact ⟨transport_routed_actual_example a,transport_routed_actual_example b,
    transport_routed_actual_example c,transport_routed_actual_example d⟩

theorem once_prepared_original_mismatch_still_refuses_every_exact_claim
    (r : Report) (w : I116.FileWire) : checkPhysicalOnce wrongAzure.text.toByteArray 11 r w = false := by
  rw [once_prepared_physical_check_is_observationally_identical]
  exact Routed611.Examples.routed_entry_rejects_every_claim_at_the_actual_late_mismatch r w

end Examples
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
