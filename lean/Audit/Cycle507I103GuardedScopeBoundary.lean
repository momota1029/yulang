import Yulang.GeneralDeclarativeI65I74GuardedSupplyEnvelope507
import Yulang.GeneralDeclarativeI65I74WithheldOriginalClash507
import Yulang.GeneralDeclarativeI65I74OrdinaryGuardFixtures504
import Yulang.GeneralDeclarativeI65I74SourceSupplyScalarFixture502

set_option maxHeartbeats 48000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScopeBoundaryAudit507
open G06Scope498 NativeCenter503 GuardFixtures504 ScalarFixture502

theorem actual_native_conflict_is_withheld_but_ordinary_only_conflict_still_issues507 :
    checkWithheldOriginalClash507 ledger503 clashKey503 = true ∧
    checkWithheldOriginalClash507 (ordinaryNominalLedger504 false) clashKey503 = false ∧
    checkWithheldOriginalClash507 (strLedger502 false) strKey502 = false ∧
    readGuardedSourceClash507 (ordinaryNominalLedger504 false) clashKey503 [] = true := by decide +kernel

theorem c503_has_an_actual_same_site_native_witness_not_only_missing_guard_data507 :
    WithheldOriginalClash507 ledger503 clashKey503 :=
  (withheld_original_clash_check_has_real_same_site_native_witness507 ledger503 clashKey503).mp
    actual_native_conflict_is_withheld_but_ordinary_only_conflict_still_issues507.1

theorem standalone_guarded_lane_preserves_actual_K2_even_for_a_good_local_packet507 :
    checkG06ActualRawRoot498 (ordinaryNominalProblem504 true) = true ∧
    readGuardedSourceClash507 (ordinaryNominalLedger504 true) clashKey503 [] = true ∧
    checkGuardedSupplyEnvelope507 (ordinaryNominalLedger504 true)
      (.inr (.positiveMismatch clashKey503)) (.inr ⟨[],[]⟩) = false ∧
    checkGuardedSupplyEnvelope507 (ordinaryNominalLedger504 true)
      (.inr .rawRoot) (.inr ⟨[],[]⟩) = true ∧
    checkGuardedSupplyEnvelope507 (ordinaryNominalLedger504 false)
      (.inr (.positiveMismatch clashKey503)) (.inr ⟨[],[]⟩) = true := by decide +kernel

theorem old_known_domain_c503_has_no_sound_G06_reader_of_any_kind507
    (reader : G06ReadConflict498) :
    ¬ G06ConflictInputExact498 ledger503.backed reader (KnownClash502 ledger503) := by
  intro h
  obtain ⟨d,_,_,found,_,_,_,_,_,_,_,reject⟩ :=
    h.2 clashKey503 unchanged_source_clash_accepts_the_ordinary_center_at_that_same_native_candidate503
  have original : CandidateTape485.OriginalRosterCell485 realProblem503 0 (0,original503) :=
    (CandidateTape485.roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  have same : d = original503 := congrArg Prod.snd (Option.some.inj
    (((CandidateTape485.roster_cell_reads_exactly_its_two_original_slots485 ..).mpr found).symm.trans
      ((CandidateTape485.roster_cell_reads_exactly_its_two_original_slots485 ..).mpr original)))
  subst d
  exact reject actualFit503 changed_center_does_not_prevent_a_real_old_model503 _
    the_same_original_candidate_has_a_real_declared_native_head503

open OpenTail414.SpecX4 (original)

theorem unchanged_g05_unresolved_token_exists_before_the_real_producer_release507 :
    readCandidateReceipt502 (guardedCandidateCatalogue507 (strLedger502 false)) 0 0 original [2] =
      some .unresolved ∧
    readCandidateReceipt502 (guardedCandidateCatalogue507 (strLedger502 false)) 0 0 original [1] = none ∧
    readCandidateReceipt502 (guardedCandidateCatalogue507 (strLedger502 true)) 0 0 original [2] = none ∧
    readCandidateReceipt502 (guardedCandidateCatalogue507 (strLedger502 true)) 0 0 original [1] =
      some .rigidMismatch := by decide +kernel

#print axioms guarded_G05_meaning_only_withholds_old_positive_mismatches507
#print axioms non_mismatch_G05_local_meanings_are_verbatim_legacy_ones507
#print axioms guarded_supply_envelope_sound_and_complete_only_for_its_new_g06_input507
#print axioms guard_does_not_change_a_non_mismatch_G06_lane507
#print axioms actual_raw_K2_keeps_priority_over_the_guarded_clash507
#print axioms withheld_original_clash_check_has_real_same_site_native_witness507
#print axioms every_old_physical_clash_is_issued_or_withheld_for_actual_native_read507
#print axioms no_old_clash_is_both_issued_and_withheld507
#print axioms actual_native_conflict_is_withheld_but_ordinary_only_conflict_still_issues507
#print axioms c503_has_an_actual_same_site_native_witness_not_only_missing_guard_data507
#print axioms standalone_guarded_lane_preserves_actual_K2_even_for_a_good_local_packet507

#print axioms old_known_domain_c503_has_no_sound_G06_reader_of_any_kind507
#print axioms unchanged_g05_unresolved_token_exists_before_the_real_producer_release507

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScopeBoundaryAudit507
