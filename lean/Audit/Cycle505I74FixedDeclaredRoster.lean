import Yulang.GeneralDeclarativeI65I74FixedDeclaredRosterMatch505
import Yulang.GeneralDeclarativeI65I74OrdinaryGuardFixtures504
import Yulang.GeneralDeclarativeI65I74ExactNativeWindowScope504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.FixedRosterFixture505
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open NativeCenter503 (realProblem503 head503 point503 original503 ledger503 actualFit503
  changed_center_does_not_prevent_a_real_old_model503)
open G06Scope498

theorem original_nonempty_declared_roster_supplies_both_actual_g05_evidence_forms505 :
    ∃ plan : FixedDeclaredRoster505 realProblem503 0 0 original503,
      checkFixedDeclaredRoster505 plan = true ∧
      LocalVerdict502 ledger503 0 0 original503 .rigidMatch ∧
      LocalModelEvidence502 ledger503 actualFit503 0 0 original503 .rigidMatch := by
  let s := realProblem503.old.state.core
  have found : anyDeepCompatibleNativeWindow504 s point503 head503 = true := by decide +kernel
  obtain ⟨window,c,bs,⟨native⟩⟩ :=
    (exact_native_window_scan_reflects_original_deep_availability504 s point503 head503).mp found
  have roster : OriginalRosterCell485 realProblem503 0 (0,original503) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  let r : FixedAuthoredNativeTask505 s := ⟨point503,head503,window⟩
  let plan : FixedDeclaredRoster505 realProblem503 0 0 original503 :=
    ⟨roster,[r],rfl,rfl⟩
  have yes : checkFixedDeclaredRoster505 plan = true := by
    apply (fixed_authored_windows_share_one_capture_exactly_when_the_bundle_accepts505 s [r]).mpr
    refine ⟨c,?_⟩
    intro request seen
    cases List.mem_singleton.mp seen
    exact ⟨bs,⟨native⟩⟩
  exact ⟨plan,yes,
    a_verified_fixed_declared_roster_has_the_actual_g05_local_source_verdict505 ledger503 plan yes,
    a_verified_fixed_declared_roster_has_the_actual_g05_model_evidence505 ledger503 plan yes
      actualFit503 changed_center_does_not_prevent_a_real_old_model503⟩

#print axioms fixed_authored_reads_assemble_original_deep_heads505
#print axioms a_verified_fixed_declared_roster_has_the_original_rigid_match505
#print axioms a_verified_fixed_declared_roster_has_the_actual_g05_local_source_verdict505
#print axioms a_verified_fixed_declared_roster_has_the_actual_g05_model_evidence505
#print axioms a_verified_fixed_declared_roster_has_g05_evidence_in_every_full_fit505
#print axioms original_nonempty_declared_roster_supplies_both_actual_g05_evidence_forms505

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.FixedRosterFixture505
