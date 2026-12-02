import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingRivals584
import Yulang.GeneralDeclarativeI65I74SurfaceS3Replay578

/-! Static registry readbacks for the frozen local routing goal. The
booleans are the preexisting source declaration gate; this is not a
runtime verdict or an authorization to claim a selected dictionary. -/
set_option maxRecDepth 17000
set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3 SurfaceA1Goal570.Positive Keep575 Third575

def rootFlags (st : Stage) (i : Nat) : List (Nat × Nat × Bool × Bool) :=
  st.registry.zipIdx.filterMap fun (r,j) =>
    if r.declaration.role = key i then some (j,r.source,r.certified,r.whereClause.isSome)
    else none

theorem actual_showpack_static_parent_is_certified :
    (Replay578.viaTape thirdFile 10).map (fun st => rootFlags st 5) =
      some [(2,6,true,true)] := by
  rw [Replay578.actual_tape_computation_formula _ _ _ third_has_actual_syntax_and_call.1 third_has_actual_syntax_and_call.2]
  decide +kernel

theorem actual_keep_static_parent_is_certified :
    (Replay578.viaTape captureFile 10).map (fun st => rootFlags st 7) =
      some [(3,8,true,false)] := by
  rw [Replay578.actual_tape_computation_formula _ _ _ capture_scope capture_call]
  decide +kernel

theorem actual_where_and_safe_rival_static_parents_are_both_certified :
    (Replay578.viaTape mixedRivalFile 11).map (fun st => rootFlags st 5) =
      some [(2,6,true,true),(4,9,true,false)] := by
  obtain ⟨sc,ca,_⟩ := actual_where_parent_and_safe_rival_are_in_scope
  rw [Replay578.actual_tape_computation_formula _ _ _ sc ca]
  decide +kernel

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
