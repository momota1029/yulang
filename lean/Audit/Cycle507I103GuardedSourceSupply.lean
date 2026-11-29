import Yulang.GeneralDeclarativeI65I74GuardedSupplyWitness507
import Yulang.GeneralDeclarativeI65I74SourceSupplyScalarFixture502
import Yulang.GeneralDeclarativeI65I74OrdinaryGuardFixtures504

set_option maxHeartbeats 50000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.GuardedSupplyAudit507
open NativeCenter503
open ScalarFixture502
open G06Scope498
open CandidateTape485
open OpenTail414.SpecX4 (fullStrProblem494 original realStrModel494 real_str_point_model_fits494)
open GuardFixtures504

/-- A real, historically positive native occurrence excludes the old backed
ordinary clash from the new scope. Neither old object is removed. -/
theorem actual_c503_is_excluded_only_from_the_repaired_positive_clash507 :
    KnownClash502 ledger503 clashKey503 ∧
    LocalVerdict502 ledger503 0 0 original503 .rigidMismatch ∧
    GuardedLocalVerdict507 ledger503 0 0 original503 .rigidMatch ∧
    ¬ GuardedSourceClash507 ledger503 clashKey503 ∧
    ¬ GuardedLocalVerdict507 ledger503 0 0 original503 .rigidMismatch ∧
    readGuardedSourceClash507 ledger503 clashKey503 [] = false := by
  have old := the_same_roster_cell_has_two_distinct_local_verdicts503
  have guarded : readGuardedSourceClash507 ledger503 clashKey503 [] = false := by decide +kernel
  have excluded : ¬ GuardedSourceClash507 ledger503 clashKey503 := by
    intro yes
    have read := (checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 ledger503 clashKey503 []).mpr ⟨yes,rfl⟩
    rw [guarded] at read
    contradiction
  have checkMismatch : checkIndependentGuardedVerdict507 ledger503 0 0 original503 .rigidMismatch = false :=
    by decide +kernel
  have noMismatch : ¬ GuardedLocalVerdict507 ledger503 0 0 original503 .rigidMismatch := by
    intro h
    have yes := (guarded_original_candidate_classifier_has_the_exact_three_local_certificates507 ..).mpr h
    rw [checkMismatch] at yes
    contradiction
  exact ⟨unchanged_source_clash_accepts_the_ordinary_center_at_that_same_native_candidate503,old.2,old.1,
    excluded,noMismatch,guarded⟩

theorem c503_repair_does_not_create_an_unresolved_claim_or_make_old_supply_true507 :
    readCandidateReceipt502 (guardedCandidateCatalogue507 ledger503) 0 0 original503 [0] = some .rigidMatch ∧
    readCandidateReceipt502 (guardedCandidateCatalogue507 ledger503) 0 0 original503 [1] = none ∧
    readCandidateReceipt502 (guardedCandidateCatalogue507 ledger503) 0 0 original503 [2] = none ∧
    ¬ SourceSupply := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    fixed_source_supply_does_not_hold_for_the_unlinked_native_and_ordinary_center503⟩

theorem same_real_c502_ledger_has_nonempty_authority_meaning_and_guarded_positive_conflict507 :
    (strLedger502 true).allowed strSite502 ∧
    readSourceFrame502 (strLedger502 true) [0] = some strSite502 ∧
    OriginalRequest502 fullStrProblem494.old.state fullStrProblem494.old.root strSite502.child ∧
    GuardedLocalVerdict507 (strLedger502 true) 0 0 original .rigidMismatch ∧
    GuardedSourceClash507 (strLedger502 true) strKey502 ∧
    Fits fullStrProblem494.old.state realStrModel494 := by
  obtain ⟨allowed,receipt,kid,_,_,fit⟩ := real_source_stage_has_permission_local_meaning_and_a_known_conflict502
  have typed : readGuardedSourceClash507 (strLedger502 true) strKey502 [] = true := by decide +kernel
  have now := ((checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 ..).mp typed).1
  exact ⟨allowed,receipt,kid,⟨strRoster502,strKey502,rfl,rfl,now⟩,now,fit⟩

theorem ordinary_authored_route_remains_positive_with_no_native_match_and_bad_tokens_stay_out507 :
    readGuardedSourceClash507 (ordinaryNominalLedger504 false) clashKey503 [] = true ∧
    readGuardedSourceClash507 (ordinaryNominalLedger504 false) clashKey503 [0] = false ∧
    readGuardedSourceClash507 (strLedger502 false) strKey502 [] = false ∧
    readCandidateReceipt502 (guardedCandidateCatalogue507 (strLedger502 true)) 0 0 original [1] =
      some .rigidMismatch := by decide +kernel

theorem c503_still_prevents_the_unrestricted_old_known_clash_interface507 :
    ¬ G06ConflictInputExact498 ledger503.backed (readGuardedSourceClash507 ledger503) (KnownClash502 ledger503) :=
  withheld_clash_cannot_complete_an_unrestricted_old_conflict_domain507 ledger503 clashKey503
    actual_c503_is_excluded_only_from_the_repaired_positive_clash507.1
    actual_c503_is_excluded_only_from_the_repaired_positive_clash507.2.2.2.1

#print axioms exact_guard_is_about_the_same_original_cell_and_no_possible_capture507
#print axioms checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507
#print axioms guarded_source_clash_refutes_the_same_actual_head_in_every_old_fit507
#print axioms guarded_original_candidate_classifier_has_the_exact_three_local_certificates507
#print axioms guarded_candidate_catalogue_compiles_exactly_into_existing_G05_local_interface507
#print axioms fixed_guarded_source_supply_holds_on_independent_original_stages507
#print axioms g04_signed_source_producer_from_the_new_guarded_supply507
#print axioms new_supply_specializes_to_g05_visits_exact_local_protocol_and_models507
#print axioms new_supply_specializes_to_unchanged_g06_interface_at_new_guarded_meaning507
#print axioms actual_c503_is_excluded_only_from_the_repaired_positive_clash507
#print axioms c503_repair_does_not_create_an_unresolved_claim_or_make_old_supply_true507
#print axioms same_real_c502_ledger_has_nonempty_authority_meaning_and_guarded_positive_conflict507
#print axioms ordinary_authored_route_remains_positive_with_no_native_match_and_bad_tokens_stay_out507
#print axioms c503_still_prevents_the_unrestricted_old_known_clash_interface507

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.GuardedSupplyAudit507
