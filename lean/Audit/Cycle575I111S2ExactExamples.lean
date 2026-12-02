import Yulang.GeneralDeclarativeI65I74SurfaceS2KeepExact575

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Concrete575
open SurfaceA1Goal570.Positive Positive575 Seed575 Keep575

theorem exact_keep_uses_the_forward_rhs_and_the_two_written_aliases :
    (37,36) ∈ keepTypedPrefix.intervals ∧ (36,37) ∉ keepTypedPrefix.intervals ∧
    (36,43) ∈ keepTypedPrefix.intervals ∧ (43,36) ∈ keepTypedPrefix.intervals := by
  have sourceRec : RecAt captureFile 9 writtenLoop := rfl
  have links : SourceItem captureFile captureCall.item.value (.inr 9) := List.mem_cons_self
  have ok := the_written_keep_typed_prefix_meets_every_S2_output_field
  have h := every_exact_prefix_has_the_forward_but_not_the_reverse_rhs ok sourceRec
  have a := the_actual_item_has_two_return_alias_edges ok links
  exact ⟨h.1,h.2,a.1,a.2⟩

#print axioms actual_seed_rec_lookup
#print axioms seed_actual_call_typing
#print axioms actual_seed_only_the_written_recursive_annotation
#print axioms seed_all_raw_equations_are_written
#print axioms seed_all_raw_intervals_are_written
#print axioms the_written_seed_typed_prefix_meets_every_S2_output_field
#print axioms actual_keep_rec_lookup
#print axioms keep_actual_call_typing
#print axioms actual_keep_only_the_written_recursive_annotation
#print axioms keep_all_raw_equations_are_written
#print axioms keep_all_raw_intervals_are_written
#print axioms the_written_keep_typed_prefix_meets_every_S2_output_field
#print axioms one_written_recursive_receipt_per_owner
#print axioms no_direct_reverse_recursive_rhs_in_original_rules
#print axioms every_exact_prefix_has_the_forward_but_not_the_reverse_rhs
#print axioms the_actual_item_has_two_return_alias_edges
#print axioms no_unique_written_role_means_no_typed_root_role
#print axioms exact_keep_uses_the_forward_rhs_and_the_two_written_aliases

#eval (seedTypedPrefix.equations.length,seedTypedPrefix.intervals,seedTypedPrefix.call.rootRole)
#eval (keepTypedPrefix.equations.length,keepTypedPrefix.intervals,keepTypedPrefix.call.rootRole)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Concrete575
