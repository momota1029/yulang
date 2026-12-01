import Yulang.GeneralDeclarativeI65I74G07FiniteFrameResidualSite516

set_option maxHeartbeats 21000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarations (DeclarationChecked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

theorem original_selected_root_frame_has_the_actual_checked_declaration516
    {p q d} (t : OriginalSelectedTree508 p q d) :
    DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles t.frame.decl := by
  cases t with
  | node e chosen kids => exact chosen.node.checked

/-- Preserve the exact selected report, not an alternative computed verdict.
Only the unobserved frame functions are replaced by finite reconstructions. -/
def restoreFiniteOriginalReportAnchor516 {p s k lo hi uKey r}
    (a : OriginalSelectedWriteAnchor515 (p := p) s k lo hi uKey r) :
    OriginalSelectedWriteAnchor515 s k lo hi uKey r :=
  let checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles a.site.frame.decl :=
    a.frame ▸ original_selected_root_frame_has_the_actual_checked_declaration516 a.tree
  ⟨a.safe,restoreFiniteResidualSite516 a.site,restoreFiniteWhereUse516 checked a.useSite,
    a.dict,restoreFiniteSelectedTree516 a.tree,
    (restoring_finite_residual_site_keeps_the_entire_original_key516 a.site checked).trans a.key,
    (finite_where_restore_keeps_the_original_source_use_key516 checked a.useSite).trans a.useKey,
    (restored_tree_starts_at_the_same_exact_authored_declaration_and_finite_frame516 a.tree).trans
      (congrArg (fun f : AuthoredBodyFrame393 p.old.state.core p.old.root => restoreFiniteOriginalFrame516 f) a.frame),
    a.originalReportTree,a.originalVerdict,
    a.originalWrites.trans (restoring_the_finite_slots_preserves_every_original_tree_write516 a.tree).symm,
    finite_residual_site_preserves_the_original_linked_input_evidence516 _ _ _ _ a.inputs,
    finite_residual_site_preserves_original_named_subtraction_without_allocating_a_new_name516
      _ _ _ _ checked a.named,
    finite_where_restore_preserves_the_raw_original_where_argument_proof516 checked a.useSite a.whereInputs⟩

theorem every_exact_selected_report_has_an_anchor_restored_from_its_finite_observed_coordinates516
    {p : FullProblem} (s : SourceLedger502 p) (k : G07Key508) (lo hi : EndpointShape508)
    (uKey : G07UseKey508) (r : Checker408.Result)
    (original : ExactResidualReport508 p s (.selected k lo hi uKey r)) :
    ∃ old new : OriginalSelectedWriteAnchor515 s k lo hi uKey r,
      new = restoreFiniteOriginalReportAnchor516 old ∧
      new.site.frame = restoreFiniteOriginalFrame516 old.site.frame ∧
      new.rows.map decodeRowWrite509 = r.writes := by
  obtain ⟨safe,a,u,d,t,key,useKey,frame,tr,verdict,writes,inputs,named,whereInputs⟩ := original
  let old : OriginalSelectedWriteAnchor515 s k lo hi uKey r :=
    ⟨safe,a,u,d,t,key,useKey,frame,tr,verdict,writes,inputs,named,whereInputs⟩
  let new := restoreFiniteOriginalReportAnchor516 old
  exact ⟨old,new,rfl,rfl,(anchor_uses_the_actual_literal_rows_in_the_original_order515 new).1⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
