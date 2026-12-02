import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingExpected584
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingSupply584

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
open SolvedWhere583 SolvedReceiver584 RootRouting584
open SurfaceA1Goal570.Positive Keep575 Third575

#print axioms wrapper_comes_from_first_actual_receiver_equation
#print axioms actual_wrapper_has_its_literal_nominal_position
#print axioms payload_in_wrapper_preserves_exact_written_field
#print axioms wrapper_is_not_on_a_nonempty_path_to_itself
#print axioms physical_receiver_is_not_any_payload_endpoint
#print axioms actual_showpack_has_a_certified_nonempty_lexical_probe
#print axioms actual_keep_has_a_positive_independent_choice_and_no_lexical_child
#print axioms separate_actual_calls_apply_the_entire_frozen_root_routing_goal
#print axioms actual_where_parent_and_safe_rival_are_in_scope
#print axioms mixed_rival_actual_call_applies_the_entire_next_goal

#print axioms actual_showpack_static_parent_is_certified
#print axioms actual_keep_static_parent_is_certified
#print axioms actual_where_and_safe_rival_static_parents_are_both_certified
#print axioms actual_keep_would_route_to_the_real_where_free_candidate
#print axioms actual_showpack_would_report_its_real_reached_child
#print axioms actual_safe_rival_cannot_mask_the_reached_where_in_the_frozen_spec
#print axioms exact_same_role_written_where_supplies_its_own_lexical_receipt
#print axioms each_written_where_can_be_joined_by_its_own_source_and_ordinal
#print axioms where_free_original_parent_cannot_acquire_another_parents_probe

def summarizeProbes (f : File) (q : Nat) :
    Option (Nat × List (Nat × Nat × Nat × Nat × Nat × Nat)) := do
  let t ← Emit574.emit f q
  let (a,ps) ← scanWrittenSolvedWhere t
  pure (a.itemSlot, ps.map fun p =>
    (p.receipt.parent.registryOrdinal,p.receipt.parent.source,p.receipt.parent.clauseSpan.startByte,
     p.fromSlot,p.field,p.targetSlot))

def summarizeRegistry (f : File) (q roleOwner : Nat) :
    Option (List (Nat × Nat × Bool × Bool)) := do
  let t ← Emit574.emit f q
  let st ← S3.Lower578.lower t
  pure (st.registry.zipIdx.filterMap fun (r,j) =>
    if r.declaration.role = key roleOwner then
      some (j,r.source,r.certified,r.whereClause.isSome)
    else none)

#eval summarizeProbes thirdFile 10
#eval summarizeProbes captureFile 10
#eval summarizeProbes recursiveRivalFile 11
#eval summarizeProbes mixedRivalFile 11
#eval summarizeRegistry thirdFile 10 5
#eval summarizeRegistry captureFile 10 7
#eval summarizeRegistry mixedRivalFile 11 5

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
