import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoutedTrace611
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5LegacyExamples610

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 Packet609 Canonical610

def HasRoutedClaim (f : File) (q : Nat) : Prop :=
  ∃ r w, checkPhysical f.text.toByteArray q r w = true

private theorem scoped_example_has_routed_claim {f : File} {q : Nat} {c : Call}
    (sc : SyntaxScope f) (call : CallAt f q c) (old : Canonical610.Examples.HasCheckedClaim f q) :
    HasRoutedClaim f q := by
  obtain ⟨r,w,old⟩ := old
  refine ⟨r,w,?_⟩
  rw [routed_physical_is_observationally_equal_on_all_byte_inputs,
    ←original_file_runner_is_exactly_the_same_bytes_and_occurrence sc call]
  exact old

theorem routed_proof_applies_to_original_zero_one_and_two_write_examples :
    HasRoutedClaim keepsRec 11 ∧ HasRoutedClaim Childless.Examples.actualDirect609 4 ∧
      HasRoutedClaim positive 11 ∧ HasRoutedClaim releaseStone 11 := by
  obtain ⟨keep,direct,rose,stone⟩ := Canonical610.Examples.fixed_actual_keep_direct_and_ground_branches_have_checked_claims
  exact ⟨scoped_example_has_routed_claim recursive_contrasts_stay_in_scope.1
      (show CallAt keepsRec 11 keepCall from rfl) keep,
    scoped_example_has_routed_claim Childless.Examples.actual_direct_file_has_original_scope
      (show CallAt Childless.Examples.actualDirect609 4 recLabelCall from rfl) direct,
    scoped_example_has_routed_claim positive_actual_canonical_grammar positive_call_at_11 rose,
    scoped_example_has_routed_claim release_actual_canonical_grammar release_call_at_11 stone⟩

theorem routed_entry_rejects_every_claim_at_the_actual_late_mismatch
    (r : Report) (w : I116.FileWire) :
    checkPhysical wrongAzure.text.toByteArray 11 r w = false := by
  rw [routed_physical_is_observationally_equal_on_all_byte_inputs]
  exact Canonical610.Examples.actual_closed_mismatch_refuses_every_positive_report_and_wire r w

theorem routed_endpoints_preserve_the_legacy_versus_physical_difference_at_an_authored_literal :
    let f := Childless.Examples.actualDirect609
    ∃ r w other, w ≠ other ∧
      checkLegacy f.text.toByteArray 4 r w = true ∧ checkLegacy f.text.toByteArray 4 r other = true ∧
      checkPhysical f.text.toByteArray 4 r w = true ∧ checkPhysical f.text.toByteArray 4 r other = false := by
  dsimp only
  let f := Childless.Examples.actualDirect609
  have sc := Childless.Examples.actual_direct_file_has_original_scope
  have call : CallAt f 4 recLabelCall := rfl
  obtain ⟨p,r,w,other,_,diff,a,b,c,d⟩ :=
    Legacy.Examples.fixed_legacy_and_physical_file_entries_differ_at_a_real_written_literal
  refine ⟨r,w,other,diff,?_,?_,?_,?_⟩
  · rw [←legacy_original_file_entry_agrees_with_routed_legacy_bytes sc call]
    exact a
  · rw [←legacy_original_file_entry_agrees_with_routed_legacy_bytes sc call]
    exact b
  · rw [routed_physical_is_observationally_equal_on_all_byte_inputs,
      ←original_file_runner_is_exactly_the_same_bytes_and_occurrence sc call]
    exact c
  · rw [routed_physical_is_observationally_equal_on_all_byte_inputs,
      ←original_file_runner_is_exactly_the_same_bytes_and_occurrence sc call]
    exact d

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611.Examples
