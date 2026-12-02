import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoute585
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingExpected584

/-! Run the identical source-only entry on full C584 fixtures. The
computed views below retain separate physical item/return slots. -/
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open SurfaceA1Goal570.Positive Positive575 Keep575 Third575
open SolvedWhere583

def outcomeCode (x : Outcome) : Nat × List Nat :=
  match x with
  | .reachedK2 ps => (0,ps.map (·.receipt.parent.registryOrdinal))
  | .uniqueWhereFree i => (1,[i])
  | .noPositiveVerdict => (2,[])

theorem actual_showPack_applies_the_closed_goal_and_forces_its_site :
    ∃ (route : Tape → Option Routing) (out : Routing) (b : Probe),
      route (Emit574.emittedTape thirdFile 10) = some out ∧
      out.outcome = .reachedK2 [b] ∧ b.receipt.parent.registryOrdinal = 2 :=
  actual_showpack_would_report_its_real_reached_child unchanged_surface_solved_root_routing_goal_holds

theorem actual_keep_applies_the_closed_goal_and_forces_unique_capture :
    ∃ (route : Tape → Option Routing) (out : Routing),
      route (Emit574.emittedTape captureFile 10) = some out ∧
      out.outcome = .uniqueWhereFree 3 :=
  actual_keep_would_route_to_the_real_where_free_candidate unchanged_surface_solved_root_routing_goal_holds

theorem actual_mixed_applies_the_closed_goal_without_losing_the_reached_where :
    ∃ (route : Tape → Option Routing) (out : Routing) (b : Probe),
      route (Emit574.emittedTape mixedRivalFile 11) = some out ∧
      out.outcome = .reachedK2 [b] ∧ b.receipt.parent.registryOrdinal = 2 ∧
      out.rows.filterMap ready = [4] :=
  actual_safe_rival_cannot_mask_the_reached_where_in_the_frozen_spec
    unchanged_surface_solved_root_routing_goal_holds

theorem both_actual_calls_apply_the_now_closed_boundary :
    ∃ (route : Tape → Option Routing) (showPack keep : Routing),
      route (Emit574.emittedTape thirdFile 10) = some showPack ∧
      route (Emit574.emittedTape captureFile 10) = some keep ∧
      OutcomeFits showPack.outcome showPack.rows ∧ OutcomeFits keep.outcome keep.rows :=
  separate_actual_calls_apply_the_entire_frozen_root_routing_goal unchanged_surface_solved_root_routing_goal_holds

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
