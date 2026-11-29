import Yulang.GeneralDeclarativeI65I74G07FixedOutputModelBoundary511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

theorem an_independent_original_proposal_means_the_same_report_in_each_model_already_satisfying_its_rows511
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (rows : List (RetainedEquation p.state.base))
    (proposal : OriginalCataloguedProposal509 s read k lo hi u r rows)
    (m : I72.Model) (oldFit : Fits p.old.state m) (rowMean : ∀ write ∈ rows,write.Means m) :
    ExactResidualEvidence508 p s m (.selected k lo hi u r) := by
  obtain ⟨d,tree,site,_fromTable,frame,valid,rfl⟩ := proposal
  obtain ⟨_safe,key,treeEq,verdict,writes,inputs,named,whereUse,useKey,child⟩ := valid
  exact ⟨site,whereUse,d,tree,key,useKey,frame,treeEq,verdict,writes,
    exact_residual_value_and_interval_do_not_invent_a_center_row508 inputs m oldFit,
    fun mode => original_named_split_preserves_each_old_actual_capture_in_all_models508 named m oldFit mode,
    (actual_where_child_keeps_its_ordinal_and_its_same_model_meaning508 whereUse child m oldFit).2,
    the_same_source_tree_has_dictionary_meaning_when_its_actual_targets_hold511 m tree oldFit
      ((physical_proposal_rows_hold_iff_all_its_actual_node_targets_hold511 m tree).mp rowMean)⟩

theorem an_accepted_prewrite_packet_has_pointwise_original_meaning_without_mutating_the_snapshot511
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (wire : G07Wire508) (rows : List (RetainedEquation p.state.base))
    (accepted : proposeFlatWrites509 s read k lo hi u r wire = some rows)
    (m : I72.Model) (oldFit : Fits p.old.state m) (rowMean : ∀ write ∈ rows,write.Means m) :
    ExactResidualEvidence508 p s m (.selected k lo hi u r) :=
  an_independent_original_proposal_means_the_same_report_in_each_model_already_satisfying_its_rows511
    s read k lo hi u r rows ((old_nat_fields_can_exactly_propose_unretained_original_writes509 ..).mp ⟨wire,accepted⟩)
    m oldFit rowMean

theorem applying_a_proposal_changes_no_fitting_model_exactly_when_its_rows_were_already_entailed511
    {p : FullProblem} (rows : List (RetainedEquation p.state.base)) :
    (∀ m, FitsFull (appendExactRows509 p rows).state m ↔ FitsFull p.state m) ↔
      ∀ m, FitsFull p.state m → ∀ row ∈ rows,row.Means m := by
  constructor
  · intro same m fit
    exact ((appending_original_target_rows_keeps_all_old_constraints509 p rows m).mp ((same m).mpr fit)).2
  · intro all m
    rw [appending_original_target_rows_keeps_all_old_constraints509]
    exact ⟨And.left,fun fit => ⟨fit,all m fit⟩⟩

theorem an_accepted_report_without_writes_already_has_meaning_in_all_old_full_fits511 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (use : G07UseKey508) (r : Checker408.Result)
    (wire : G07Wire508) (rows : List (RetainedEquation p.state.base))
    (accepted : proposeFlatWrites509 s read k lo hi use r wire = some rows) (noWrites : r.writes = []) :
    ∀ m, FitsFull p.state m → ExactResidualEvidence508 p s m (.selected k lo hi use r) := by
  have rowsEmpty : rows = [] := by
    apply List.map_eq_nil_iff.mp
    exact (a_successful_flat_proposal_means_the_same_report_in_every_postwrite_fit509 s read
      k lo hi use r wire rows accepted).1.trans noWrites
  intro m fit
  apply an_accepted_prewrite_packet_has_pointwise_original_meaning_without_mutating_the_snapshot511
    s read k lo hi use r wire rows accepted m fit.1
  intro row member
  rw [rowsEmpty] at member
  cases member

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
