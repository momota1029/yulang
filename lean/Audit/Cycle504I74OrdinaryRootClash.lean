import Yulang.GeneralDeclarativeI65I74OrdinaryGuardFixtures504

set_option maxHeartbeats 10000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.GuardFixtures504
open NativeCenter503
open G06Scope498
open CandidateTape485 (roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeOrigins321 (from_source)
open GeneralDeclarativeLowerKnown321 (alias_refl)

private theorem known_ordinary_nominal_clash504 (cyclic : Bool) :
    KnownClash502 (ordinaryNominalLedger504 cyclic) clashKey503 := by
  cases cyclic <;>
    refine ⟨original503,head503,point503,.nominal 9 [],.nominal 9 [],[],
      (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel),
      rfl,rfl,rfl,rfl,.here,rfl,.here,?_,alias_refl _,rfl,by decide⟩ <;>
    exact from_source (ordinaryNominalLedger504 _).backed rfl

theorem actual_nominal_application_without_a_native_window_accepts_the_ordinary_gate504 :
    checkOrdinaryRootClash504 (ordinaryNominalLedger504 false) clashKey503 ⟨[],[]⟩ = true := by
  apply (guarded_positive_packet_is_exact_for_the_named_scope504 ..).mpr
  refine ⟨?_,(executable_ordinary_root_guard_is_exact504 ..).mp ?_,
    known_ordinary_nominal_clash504 false,rfl⟩
  · rw [← g06_raw_root_test_does_not_need_a_support_table498]
    decide +kernel
  · decide +kernel

theorem the_new_positive_scope_is_not_empty_in_an_old_model_or_full_model504 :
    Fits (ordinaryNominalProblem504 false).old.state ordinaryNominalModel504 ∧
    G06OriginalModelEvidence498 ordinaryNominalModel504 (ordinaryNominalLedger504 false).allowed
      (.positiveMismatch clashKey503) ∧
    ∃ d, LocalModelEvidence502 (ordinaryNominalLedger504 false) ordinaryNominalModel504 0 0 d .rigidMismatch := by
  refine ⟨ordinary_nominal_fixture_has_a_real_old_fit504,
    positive_gate_supplies_the_original_G06_model_evidence_for_every_old_fit504
      (ordinaryNominalLedger504 false) clashKey503 ⟨[],[]⟩
      actual_nominal_application_without_a_native_window_accepts_the_ordinary_gate504
      ordinaryNominalModel504 ordinary_nominal_fixture_has_a_real_old_fit504,?_⟩
  exact guarded_packet_supplies_the_G05_mismatch_meaning_in_the_same_model504
    (ordinaryNominalLedger504 false) clashKey503 ⟨[],[]⟩
    actual_nominal_application_without_a_native_window_accepts_the_ordinary_gate504
    ordinaryNominalModel504 ((fits_iff_fitsFull_liftState ..).mp ordinary_nominal_fixture_has_a_real_old_fit504)

private theorem checked_actual_mixed_native_window504 :
    anyAuthorisedNativeWindow504 realProblem503.old.state.core point503 head503 = true := by
  let s := realProblem503.old.state.core
  have source : s.origins[0]? = some nativeOrigin503 := by rfl
  have ends : checkG06NativeEndpoints499 point503 s head503 nativeOrigin503 nativeOrigin503 =
      true := by decide +kernel
  have picked : readG06NativeSourcePair499 s point503 head503 0 0 =
      some (nativeOrigin503,nativeOrigin503) := by
    simp [readG06NativeSourcePair499,source,ends,Bind.bind,Option.bind]
  have license : GeneralDeclarativeWitnessSparseIntervals357.hasLicense s.current.environment
      s.modes (9,0) = true := by decide +kernel
  have licensed : (GeneralDeclarativeWitnessSparseIntervals357.visited nativeOrigin503.endpoint ++
      GeneralDeclarativeWitnessSparseIntervals357.visited nativeOrigin503.endpoint).all
      (GeneralDeclarativeWitnessSparseIntervals357.hasLicense s.current.environment s.modes) = true := by
    simp [nativeOrigin503, GeneralDeclarativeWitnessSparseIntervals357.visited,
      GeneralDeclarativeWitnessSparseIntervals357.visitedList, license]
  have emitted : CommonRecursiveNominalIntervals.compileInContext s.modes false
      nativeOrigin503.endpoint nativeOrigin503.endpoint = some [] := by decide +kernel
  have window : checkG06ModeWindow499 s point503 head503 0 0 = true := by
    simp [checkG06ModeWindow499,picked,checkG06DeclaredComparison499,licensed,emitted]
  obtain ⟨mode,_⟩ := checked_g06_declared_window_stays_at_the_two_indexed_origins499 _ _ _ _ _ window
  exact (native_window_search_is_exact504 ..).mpr ⟨mode⟩

theorem the_original_mixed_counterexample_is_not_a_positive_packet_of_the_repair504 :
    checkSourceSupplyClash503 ledger503 clashKey503 ⟨[],[]⟩ = true ∧
    checkOrdinaryRootClash504 ledger503 clashKey503 ⟨[],[]⟩ = false := by
  have opened : readOrdinaryRoot504 realProblem503 clashKey503 = some (head503,point503,.nominal 9 []) :=
    by rfl
  have guard : checkOrdinaryRootNoWindow504 realProblem503 clashKey503 = false := by
    simp [checkOrdinaryRootNoWindow504,opened,checked_actual_mixed_native_window504]
  exact ⟨(the_executable_clash_dispatch_has_the_same_unlinked_native_counterexample503).1,
    by simp [checkOrdinaryRootClash504,guard]⟩

theorem the_same_scoped_clash_defers_to_the_real_raw_root_cycle504 :
    checkG06ActualRawRoot498 (ordinaryNominalProblem504 true) = true ∧
    readGuardedOrdinaryClash504 (ordinaryNominalLedger504 true) clashKey503 [] = true ∧
    checkOrdinaryRootClash504 (ordinaryNominalLedger504 true) clashKey503 ⟨[],[]⟩ = false := by
  have cycle : checkG06ActualRawRoot498 (ordinaryNominalProblem504 true) = true := by decide +kernel
  have inScope := (executable_ordinary_root_guard_is_exact504
    (ordinaryNominalProblem504 true) clashKey503).mp (by decide +kernel)
  exact ⟨cycle,(refined_conflict_decoder_keeps_the_origin_judgment_and_one_empty_token504 ..).mpr
    ⟨⟨known_ordinary_nominal_clash504 true,inScope⟩,rfl⟩,by simp [checkOrdinaryRootClash504,cycle]⟩

theorem actual_guard_rejects_wrong_address_site_token_and_nonbacked_row504 :
    checkOrdinaryRootClash504 (ordinaryNominalLedger504 false)
      {clashKey503 with originalArgument := (0,1,0)} ⟨[],[]⟩ = false ∧
    checkOrdinaryRootClash504 (ordinaryNominalLedger504 false)
      {clashKey503 with originalSite := 8} ⟨[],[]⟩ = false ∧
    checkOrdinaryRootClash504 (ordinaryNominalLedger504 false) clashKey503 ⟨[],[0]⟩ = false ∧
    checkOrdinaryRootClash504 (ordinaryNominalLedger504 false)
      {clashKey503 with equation := ⟨8,physicalString503.right⟩} ⟨[],[]⟩ = false :=
  by decide +kernel

#print axioms native_window_search_is_exact504
#print axioms false_native_window_search_excludes_exactly_the_original_window504
#print axioms exact_directed_zero_action_origin504
#print axioms exact_root_locator504
#print axioms executable_ordinary_root_guard_is_exact504
#print axioms checked_no_window_root_has_the_missing_ordinary_tag_in_every_old_fit504
#print axioms nonapplication_root_gate_is_a_special_case504
#print axioms guarded_positive_packet_is_exact_for_the_named_scope504
#print axioms positive_gate_preserves_the_old_diagnostic_but_adds_the_independent_guard504
#print axioms positive_gate_supplies_the_original_G06_model_evidence_for_every_old_fit504
#print axioms old_model_meaning_is_not_required_to_run_the_positive_gate504
#print axioms guarded_root_conflict_refutes_the_actual_model_head504
#print axioms guarded_packet_supplies_the_G05_mismatch_meaning_in_the_same_model504
#print axioms refined_conflict_decoder_keeps_the_origin_judgment_and_one_empty_token504
#print axioms repaired_decoder_supplies_exact_original_G06_conflict_input_on_its_named_scope504
#print axioms old_envelope_keeps_actual_model_evidence_for_every_accept_on_the_scoped_input504
#print axioms direct_guard_and_scoped_old_envelope_agree_for_positive_packets504
#print axioms the_new_positive_scope_is_not_empty_in_an_old_model_or_full_model504
#print axioms the_original_mixed_counterexample_is_not_a_positive_packet_of_the_repair504
#print axioms the_same_scoped_clash_defers_to_the_real_raw_root_cycle504
#print axioms actual_guard_rejects_wrong_address_site_token_and_nonbacked_row504

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.GuardFixtures504
