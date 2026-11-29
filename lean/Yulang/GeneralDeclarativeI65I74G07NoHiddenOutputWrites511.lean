import Yulang.GeneralDeclarativeI65I74G07SameModelProposedWrites511
import Yulang.GeneralDeclarativeI65I74ResidualSubgoal508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

private theorem an_actual_event_has_empty_rows_exactly_when_it_has_no_requested_outputs511
    {p : FullProblem} {q : I72.Request} (e : Event p.old.state q) :
    originalEventRows509 (p:=p) e = [] ↔ q.demand.outputs = [] := by
  rw [←List.length_eq_zero_iff,←List.length_eq_zero_iff]
  simp [originalEventRows509]

mutual
theorem an_actual_residual_tree_can_be_write_free_only_if_every_node_is_outputless511
    {p q d} (tree : OriginalSelectedTree508 p q d) :
    originalTreeRows509 tree = [] ↔ NoOriginalOutputsTree508 tree := by
  cases tree with
  | node e sel kids =>
    simp only [originalTreeRows509,NoOriginalOutputsTree508,List.append_eq_nil_iff,
      an_actual_event_has_empty_rows_exactly_when_it_has_no_requested_outputs511,
      an_actual_residual_forest_can_be_write_free_only_if_every_node_is_outputless511 kids]

theorem an_actual_residual_forest_can_be_write_free_only_if_every_node_is_outputless511
    {p qs ds} (forest : OriginalSelectedForest508 p qs ds) :
    originalForestRows509 forest = [] ↔ NoOriginalOutputsForest508 forest := by
  cases forest with
  | nil => simp [originalForestRows509,NoOriginalOutputsForest508]
  | cons e rest =>
    simp only [originalForestRows509,NoOriginalOutputsForest508,List.append_eq_nil_iff,
      an_actual_residual_tree_can_be_write_free_only_if_every_node_is_outputless511 e,
      an_actual_residual_forest_can_be_write_free_only_if_every_node_is_outputless511 rest]
end

theorem an_accepted_outputless_report_never_hides_a_write_of_its_original_tree511 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (wire : G07Wire508) (rows : List (RetainedEquation p.state.base))
    (accepted : proposeFlatWrites509 s read k lo hi u r wire = some rows) (none : r.writes = []) :
    ∃ (d : CommonRoleOutermostResolver.Dictionary) (tree : OriginalSelectedTree508 p p.old.root d),
      r.writes = exactTreeWrites508 tree ∧ NoOriginalOutputsTree508 tree := by
  have exactSource := (old_nat_fields_can_exactly_propose_unretained_original_writes509 ..).mp ⟨wire,accepted⟩
  obtain ⟨d,tree,site,_from,_same,proposal,_written⟩ := exactSource
  have writes := proposal.2.2.2.2.1
  have empty : originalTreeRows509 tree = [] := by
    apply List.map_eq_nil_iff.mp
    rw [physical_tree_rows_reencode_the_exact_preorder_writes509 tree,←writes,none]
  exact ⟨d,tree,writes,(an_actual_residual_tree_can_be_write_free_only_if_every_node_is_outputless511 tree).mp empty⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
