import Yulang.GeneralDeclarativeI65I74SurfaceSourceJointActual590
import Yulang.GeneralDeclarativeI65I74SurfaceWrittenLabel590
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveRenamed583
import Yulang.GeneralDeclarativeI65I74SurfaceReverseCounterfactual590
import Yulang.GeneralDeclarativeI65I74SurfaceWrapperClasses590

open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
open S1 S2 S2.RecursivePrincipal582 S2.RecursivePrincipal582.Joint590
open S2.RecursivePrincipal582.RootRouting584
open Positive Third575
open Yulang.CommonRoleRegularGraph

#print axioms raw_alias_bounds_return_to_each_other
#print axioms raw_alias_slots_have_nonempty_returns
#print axioms raw_reach_of_rhs_starts_only_at_rhs
#print axioms no_raw_slot_returns_through_the_written_rhs
#print axioms any_nonempty_payload_path_in_the_solved_view_ends_at_return
#print axioms solved_payload_returns_exactly_at_the_physical_return
#print axioms solved_item_visits_return_but_never_returns_to_its_own_slot
#print axioms scoped_original_file_supplies_a_single_joint_solution_and_route
#print axioms real_showpack_file_gets_the_joint_receipt
#print axioms real_keep_file_gets_the_joint_receipt
#print axioms real_keep_and_showpack_share_inference_but_not_positive_file_acceptance
#print axioms actual_36_37_43_are_not_identified_by_the_joint_type_equality
#print axioms literal_field_key_is_injective
#print axioms finite_subtype_preserves_required_field
#print axioms distinct_written_fields_separate_independent_loop_types
#print axioms literal_rename_cannot_be_hidden_by_the_actual_bottom_instances
#print axioms nonreceiver_wrapper_slot_is_a_payload_slot
#print axioms wrapper_observation_classes_are_exactly_nominal_and_payload
#print axioms wrapper_bisimulation_keeps_the_two_exact_classes
#print axioms only_the_structural_class_is_read_as_regular_in_the_wrapper
#print axioms reverse_edge_collapses_all_slots_to_the_independent_type
#print axioms unchanged_bottom_satisfies_both_distinct_raw_model_families
#check tail_uses_the_real_source_and_solver
#check real_keep_and_showpack_share_inference_but_not_positive_file_acceptance

#eval [retNode,rhsNode,itemNode].map (fun n => ((rawNext n).map Fin.val,
  (successors (SolvedView583.graphOf (fromKnownCache actualRecursiveComponent)) n).map Fin.val))

#eval [thirdFile,captureFile,tailFile,seedFile].map fun f =>
  let t := Emit574.emittedTape f 10
  let physical := (inferWrittenRecursiveScheme t).map (fun (a,_) =>
    (a.retSlot,a.rhsSlot,a.itemSlot,a.nextLabel))
  let diagnostic := (routeWrittenSolvedRoot t).map fun o =>
    match o.outcome with
    | .reachedK2 bs => (0,bs.map (fun (b : SolvedWhere583.Probe) => b.receipt.parent.registryOrdinal))
    | .uniqueWhereFree slot => (1,[slot])
    | .noPositiveVerdict => (2,[])
  (physical,diagnostic)

#eval let g := SolvedReceiver584.wrap (fromKnownCache actualRecursiveComponent) listKey
  let all := List.finRange 4
  (all.map (Yulang.CommonRoleGraphBisimulation.regularAt g),
    all.map fun i => all.map (Yulang.CommonRoleGraphBisimulation.bisimilar g i))

#eval let t := Emit574.emittedTape thirdFile 10
  ((checkedInferWrittenRecursiveScheme t).isSome,
    (checkedInferWrittenRecursiveScheme {t with links := []}).isSome)
