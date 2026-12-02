import Yulang.GeneralDeclarativeI65I74SurfaceLinkSeparationActual592

/-! In the existing scoped implementation the archived link field is
not a premise of solving or routing. This is a boundary audit, not a
proposal to remove links, change K2, or accept a supplied edited tape. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open S2 S2.S3 S2.RecursivePrincipal582 S2.RecursivePrincipal582.Joint590
open S2.RecursivePrincipal582.SolvedWhere583 S2.RecursivePrincipal582.RootRouting584
open S2.Third575

theorem actual_recursive_inference_ignores_the_recorded_link_field (t : Tape) (ls : List Link) :
    inferWrittenRecursiveScheme {t with links := ls} = inferWrittenRecursiveScheme t := rfl

theorem actual_solved_root_router_ignores_the_recorded_link_field (t : Tape) (ls : List Link) :
    routeWrittenSolvedRoot {t with links := ls} = routeWrittenSolvedRoot t := rfl

theorem solved_where_scan_ignores_the_recorded_link_field (t : Tape) (ls : List Link) :
    scanWrittenSolvedWhere {t with links := ls} = scanWrittenSolvedWhere t := rfl

def thirdTape : Tape := Emit574.emittedTape thirdFile 10
def thirdBinderLink : Link := ⟨6,.whereBinder,6⟩
def thirdWithoutBinderLink : Tape := dropOneLink thirdTape thirdBinderLink

theorem actual_recursive_solver_and_router_can_run_after_dropping_the_required_lexical_link :
    checkLinkField thirdFile thirdWithoutBinderLink = false ∧
    ∃ a s out, inferWrittenRecursiveScheme thirdTape = some (a,s) ∧
      inferWrittenRecursiveScheme thirdWithoutBinderLink = some (a,s) ∧
      routeWrittenSolvedRoot thirdTape = some out ∧
      routeWrittenSolvedRoot thirdWithoutBinderLink = some out := by
  obtain ⟨st,out,packet,j⟩ := real_showpack_file_gets_the_joint_receipt
  have existsBefore : OriginalLink thirdFile thirdBinderLink :=
    ⟨SurfaceA1Goal570.Positive.captureImpl2,⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,rfl,rfl,rfl,rfl⟩
  have no : thirdBinderLink ∉ thirdWithoutBinderLink.links := by
    intro h
    exact (of_decide_eq_true (List.mem_filter.mp h).2) rfl
  exact ⟨deleting_a_written_link_fails_the_link_check existsBefore no,_,_,out,j.realSolver,
    (actual_recursive_inference_ignores_the_recorded_link_field _ _).trans j.realSolver,
    j.realRoute,(actual_solved_root_router_ignores_the_recorded_link_field _ _).trans j.realRoute⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
