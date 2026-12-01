import Yulang.GeneralDeclarativeI65I74SourceSupplyClashDispatch503
import Yulang.GeneralDeclarativeI65I74SourceSupplyScalarRealization502

set_option maxHeartbeats 9000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
open OpenTail414.SpecX4 (fullStrProblem494 original realStrModel494 real_str_point_model_fits494)
open CandidateTape485 (G05ExactLocalProtocol487)
open G06Scope498

private def independentScalarClassifier503 (done : Bool) : CandidateReceipt502 → Bool :=
  fun r => decide (r.index = 0 ∧ r.ordinal = 0 ∧ r.declaration = original ∧ r.verdict = scalarStageVerdict502 done)

theorem the_scalar_G05_catalogue_has_a_real_computable_classifier_before_and_after_release503
    (done : Bool) :
    G05ExactLocalProtocol487 (readCandidateReceipt502
      (chooseCandidateCatalogue503 (p := fullStrProblem494) (independentScalarClassifier503 done)))
      (LocalVerdict502 (strLedger502 done)) := by
  apply any_exact_independent_classifier_compiles_to_the_existing_G05_receipt_protocol503
  intro row _
  rw [all_original_G05_source_meanings_in_this_scalar_stage_are_exactly_one_verdict502]
  simp [independentScalarClassifier503]

theorem generated_finite_scalar_receipts_keep_the_exact_candidate_and_clash_after_release503 :
    readCandidateReceipt502
        (chooseCandidateCatalogue503 (p := fullStrProblem494) (independentScalarClassifier503 false))
        0 0 original [2] = some .unresolved ∧
    readCandidateReceipt502
        (chooseCandidateCatalogue503 (p := fullStrProblem494) (independentScalarClassifier503 true))
        0 0 original [1] = some .rigidMismatch ∧
    readCandidateReceipt502
        (chooseCandidateCatalogue503 (p := fullStrProblem494) (independentScalarClassifier503 true))
        0 0 original [2] = none ∧
    checkSourceSupplyClash503 (strLedger502 true) strKey502 ⟨[],[]⟩ = true ∧
    checkSourceSupplyClash503 (strLedger502 false) strKey502 ⟨[],[]⟩ = false ∧
    checkSourceSupplyClash503 (strLedger502 true) {strKey502 with originalSite := 2} ⟨[],[]⟩ = false ∧
    checkSourceSupplyClash503 (strLedger502 true) strKey502 ⟨[],[0]⟩ = false := by
  decide +kernel

theorem the_fully_computed_scalar_conflict_still_has_real_same_old_state_model_evidence503 :
    Fits fullStrProblem494.old.state realStrModel494 ∧
    G06OriginalModelEvidence498 realStrModel494 (strLedger502 true).allowed (.positiveMismatch strKey502) :=
  ⟨real_str_point_model_fits494,
    the_same_computed_conflict_packets_have_old_model_evidence_when_independently_interpreted503
      (this_nonempty_original_source_ledger_has_the_whole_model_part502 true)
      strKey502 ⟨[],[]⟩ generated_finite_scalar_receipts_keep_the_exact_candidate_and_clash_after_release503.2.2.2.1
      realStrModel494 real_str_point_model_fits494⟩

#print axioms executable_clash_start_is_exactly_its_original_roster_and_translated_argument503
#print axioms the_computable_source_clash_test_is_exact_for_every_independent_ledger503
#print axioms the_executable_catalogue_feeds_the_original_key_decoder_exactly503
#print axioms exact_positive_source_receipts_need_no_classical_selection_of_the_clash_keys503
#print axioms compiled_clash_input_keeps_the_original_raw_root_priority_and_exact_local_token503
#print axioms the_same_computed_conflict_packets_have_old_model_evidence_when_independently_interpreted503
#print axioms exact_G05_classifier_plus_independent_ledger_supplies_both_receipt_lists503
#print axioms the_scalar_G05_catalogue_has_a_real_computable_classifier_before_and_after_release503
#print axioms generated_finite_scalar_receipts_keep_the_exact_candidate_and_clash_after_release503
#print axioms the_fully_computed_scalar_conflict_still_has_real_same_old_state_model_evidence503

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
