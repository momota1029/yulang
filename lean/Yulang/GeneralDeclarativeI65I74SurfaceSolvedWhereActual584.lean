import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereExact584
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereExamples583
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereRivals583

/-! Real source regressions for the closed, unchanged C583 statement.
The successes are lexical receipts only, not results of role election. -/
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedWhere583

open SurfaceA1Goal570.Positive Positive575 Keep575 Third575 S3.NominalWhere579

theorem actual_showpack_scan_has_its_one_written_probe :
    scanWrittenSolvedWhere (Emit574.emittedTape thirdFile 10) =
      some (actualRecursiveComponent,[expectedProbe actualRecursiveComponent seedReceipt]) := by
  obtain ⟨sc,ca,em,raw⟩ := actual_show_pack_supplies_all_regular_input_premises
  obtain ⟨xs,reads,ran,_⟩ := exact_source_read_and_solver_certify_every_probe sc ca em raw
  have exact : xs = [seedReceipt] :=
    Option.some.inj (reads.symm.trans three_original_sources_erase_no_pending_where.2.2)
  rw [exact] at ran
  exact ran

theorem actual_keep_scan_has_no_child_despite_same_solved_component :
    scanWrittenSolvedWhere (Emit574.emittedTape captureFile 10) =
      some (actualRecursiveComponent,[]) := by
  obtain ⟨sc,ca,em,raw⟩ := actual_keep_supplies_all_regular_input_premises
  obtain ⟨xs,reads,ran,_⟩ := exact_source_read_and_solver_certify_every_probe sc ca em raw
  have exact : xs = [] :=
    Option.some.inj (reads.symm.trans three_original_sources_erase_no_pending_where.2.1)
  rw [exact] at ran
  exact ran

theorem actual_rival_source_uses_the_closed_fixed_goal :
    ∃ (scan : Tape → Option (ValueComponent × List Probe)) (a : ValueComponent) (xs : List Probe),
      scan (Emit574.emittedTape recursiveRivalFile 11) = some (a,xs) ∧
      read (Emit574.emittedTape recursiveRivalFile 11) = some (xs.map Probe.receipt) :=
  real_recursive_rivals_apply_the_entire_fixed_goal unchanged_surface_solved_where_goal_holds

end SolvedWhere583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
