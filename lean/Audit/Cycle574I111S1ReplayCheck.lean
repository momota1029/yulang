import Yulang.GeneralDeclarativeI65I74SurfaceS1ReplayCheck574
import Yulang.GeneralDeclarativeI65I74SurfaceS1SeedExact573
import Yulang.GeneralDeclarativeI65I74SurfaceS1DuplicateRow573

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
open SurfaceA1Goal570.Positive Probe573 ProbeExact573 DuplicateRow573

theorem check_accepts_the_real_seed_tape :
    checkSourceTape seedFile 10 seedTapeProbe = true :=
  (check_source_tape_exact _ _ _).2
    ⟨seedCall,seed_scope,seed_call,the_hand_addressed_seed_tape_satisfies_every_output_field⟩

theorem check_rejects_wrong_bytes_same_span :
    checkSourceTape seedFile 10 wrongChildBytesTape = false := by
  apply check_source_tape_rejects
  intro c call
  rw [has_actual_call_payload_unique call seed_call]
  exact frozen_exact_tape_rejects_a_same_span_byte_substitution

theorem check_rejects_duplicate_row_with_same_membership :
    checkSourceTape seedFile 10 duplicateChild = false := by
  apply check_source_tape_rejects
  intro c call
  rw [has_actual_call_payload_unique call seed_call]
  exact duplicating_a_child_is_not_exact

theorem check_rejects_the_wrong_lexical_role :
    checkSourceTape seedFile 10 wrongRoleTape = false := by
  apply check_source_tape_rejects
  intro c call
  rw [has_actual_call_payload_unique call seed_call]
  exact changing_only_the_referenced_role_cannot_pass_exact_tape

theorem check_rejects_non_call_original_address :
    checkSourceTape seedFile 9 seedTapeProbe = false := by
  have no : hasActualCall seedFile 9 = false := rfl
  simp [checkSourceTape,no]

#print axioms has_actual_call_exact
#print axioms check_source_tape_exact
#print axioms check_source_tape_rejects
#print axioms has_actual_call_payload_unique
#print axioms check_accepts_the_real_seed_tape
#print axioms check_rejects_wrong_bytes_same_span
#print axioms check_rejects_duplicate_row_with_same_membership
#print axioms check_rejects_the_wrong_lexical_role
#print axioms check_rejects_non_call_original_address

#eval [checkSourceTape seedFile 10 seedTapeProbe,
  checkSourceTape seedFile 10 wrongChildBytesTape,
  checkSourceTape seedFile 10 duplicateChild,
  checkSourceTape seedFile 10 wrongRoleTape,
  checkSourceTape seedFile 9 seedTapeProbe]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
