import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRouteReplay585
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootPhysicalReplay585
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootCompleteness585
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootReachedInventory585
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootDomain585

open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
open S1 S2 Positive Positive575 Third575 Keep575 RecursivePrincipal582 RootRouting584 SolvedWhere583

#print axioms actual_showPack_applies_the_closed_goal_and_forces_its_site
#print axioms actual_keep_applies_the_closed_goal_and_forces_unique_capture
#print axioms actual_mixed_applies_the_closed_goal_without_losing_the_reached_where
#print axioms both_actual_calls_apply_the_now_closed_boundary
#print axioms written_role_is_named_output_free_and_unary
#print axioms shape_metadata_produces_the_checked_constructor
#print axioms every_written_stage_entry_is_certified
#print axioms every_original_routed_row_is_confirmed
#print axioms exact_independent_election_iff_computed_recursive_route
#print axioms a_reached_authored_where_is_not_an_old_positive_election
#print axioms positive_route_has_actually_selected_the_located_body
#print axioms every_positive_recursive_source_dictionary_gets_its_original_body

#print axioms reached_inventory_contains_exactly_all_original_solved_wheres
#print axioms every_written_probe_occurs_in_the_reported_local_reached_list

#print axioms multiple_written_method_roles_do_not_choose_one_to_route
#print axioms a_genuine_written_enum_does_not_run_this_recursive_lane

-- Executable results, kept separate from kernel theorem axioms.
#eval (routeWrittenSolvedRoot (Emit574.emittedTape thirdFile 10)).map (fun r => outcomeCode r.outcome)
#eval (routeWrittenSolvedRoot (Emit574.emittedTape captureFile 10)).map (fun r => outcomeCode r.outcome)
#eval (routeWrittenSolvedRoot (Emit574.emittedTape mixedRivalFile 11)).map (fun r => outcomeCode r.outcome)
#eval observedRoute (Emit574.emittedTape thirdFile 10)
#eval observedRoute (Emit574.emittedTape captureFile 10)
#eval observedRoute (Emit574.emittedTape mixedRivalFile 11)

-- Two original parents with the same child path are both retained.
#eval (routeWrittenSolvedRoot (Emit574.emittedTape recursiveRivalFile 11)).map (fun r => outcomeCode r.outcome)
#eval observedRoute (Emit574.emittedTape recursiveRivalFile 11)

-- Replay the independent selected body reader using the actual Keep route.
#eval show Option (Nat × Nat × Nat × Nat × String × Bool) from do
  let t := Emit574.emittedTape captureFile 10
  let p ← Lower576.lower t
  let st ← S3.Lower578.lower t
  let out ← routeWrittenSolvedRoot t
  match out.outcome with
  | .uniqueWhereFree j =>
    let rep ← positiveReportAt p st j
    pure (rep.rootBody.registryOrdinal,rep.rootBody.sourceDecl,rep.rootBody.rhs.span.startByte,
      rep.rootBody.rhs.span.endByte,rep.rootBody.rhs.value,rep.writes.isEmpty && rep.child.isNone)
  | _ => none
