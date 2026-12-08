import Yulang.I144JoinedGroundGapC695
import Yulang.I144OutsideControlsC695
import Yulang.I144InheritedControlsC695
import Yulang.I144AlignedRecordTailC695
open Yulang.I144 C695
open C690.Controls (ground unionFixture ordinaryFixture)
#print axioms KernelBoundary.initial_none
#print axioms KernelBoundary.prepared_none
#print axioms KernelBoundary.resumed_none
#print axioms KernelBoundary.initial_infer_pending
#print axioms KernelBoundary.actual_resume_pending
#print axioms KernelBoundary.actual_begin
#print axioms KernelBoundary.actual_run
#print axioms KernelBoundary.actual_pending_no_output
#print axioms KernelBoundary.actual_models_nonempty
#print axioms KernelBoundary.actual_counterexample
#print axioms KernelBoundary.ground_entry_not_full
#print axioms KernelBoundary.joined_entry_not_full
#print axioms KernelBoundary.shadow_pending_receipt
#print axioms KernelBoundary.first_ground_obligation_fails
#print axioms KernelBoundary.deadline_assessment
#print axioms CoverageCriterion.has_residual_no_scheme
#print axioms CoverageCriterion.ground_listed_iff
#print axioms CoverageCriterion.ground_principal_iff
#print axioms CoverageCriterion.all_listed_in_F_iff
#print axioms CoverageCriterion.all_principal_in_F_iff
#print axioms CoverageCriterion.inherited_listed
#print axioms CoverageCriterion.inherited_principal_of_minimum
#print axioms CoverageCriterion.inherited_actual_of_checked_positive
#print axioms CoverageCriterion.checked_original_relay
#print axioms CoverageCriterion.checked_relay_is_actual_and_exact
#print axioms Outside.ground_retains
#print axioms Outside.union_contra_retained_model
#print axioms Outside.protect_retained_model
#print axioms AlignedRecord.finite_split
#print axioms AlignedRecord.split_hidden
#print axioms AlignedRecord.tail_exact
#print axioms AlignedRecord.record_exact
#print axioms AlignedRecord.exact_visible_fields_only
#print axioms AlignedRecord.naive_tail_replacement_fails
#guard (FamilyHandoff.Joined (ground unionFixture)).remaining.isSome
#guard !(FamilyHandoff.Joined (ground unionFixture)).rejects
#guard (FamilyHandoff.Joined (ground unionFixture)).plans.isEmpty
#guard !(FamilyHandoff.Joined (ground ordinaryFixture)).plans.isEmpty
#guard (FamilyHandoff.Joined (ground ordinaryFixture)).remaining.isNone
#guard (FamilyHandoff.Joined C693.Structural.Controls.outsideTerm).remaining.isSome
#guard (FamilyHandoff.Joined NestedFinite.program).plans.isEmpty
#guard (FamilyHandoff.Joined NestedFinite.program).remaining.isSome
#guard !(FamilyHandoff.Joined NestedFinite.program).rejects
#guard !(C695.run (ground Controls.earlyReturned)).plans.isEmpty
