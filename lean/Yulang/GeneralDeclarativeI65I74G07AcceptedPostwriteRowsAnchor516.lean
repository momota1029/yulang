import Yulang.GeneralDeclarativeI65I74G07SelectedReportCoverage516

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

theorem exact_prewrite_selected_report_is_not_an_unindexed_opaque_value516
    {p : FullProblem} (s : SourceLedger502 p) (k : G07Key508) (lo hi : EndpointShape508)
    (uKey : G07UseKey508) (r : Checker408.Result) :
    ExactResidualReport508 p s (.selected k lo hi uKey r) ↔
      Nonempty (OriginalSelectedWriteAnchor515 s k lo hi uKey r) := by
  constructor
  · rintro ⟨safe,a,u,d,t,key,useKey,frame,tr,verdict,writes,inputs,named,whereInputs⟩
    exact ⟨⟨safe,a,u,d,t,key,useKey,frame,tr,verdict,writes,inputs,named,whereInputs⟩⟩
  · rintro ⟨a⟩
    exact ⟨a.safe,a.site,a.useSite,a.dict,a.tree,a.key,a.useKey,a.frame,a.originalReportTree,
      a.originalVerdict,a.originalWrites,a.inputs,a.named,a.whereInputs⟩

theorem successful_proposal_returns_the_very_rows_of_an_addressed_exact_original_anchor516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (uKey : G07UseKey508) (r : Checker408.Result)
    (w : G07Wire508) (rows : List (RetainedEquation p.state.base))
    (ok : proposeFlatWrites509 s read k lo hi uKey r w = some rows) :
    ∃ a : OriginalSelectedWriteAnchor515 s k lo hi uKey r,
      OriginalTreeAddressed509 read a.tree ∧ a.rows = rows ∧
      ∀ m, FitsFull a.post.state m →
        ExactResidualEvidence508 a.post (appendSourceLedger509 a.rows s) m
          (.selected k lo hi uKey r) := by
  have proposal := (old_nat_fields_can_exactly_propose_unretained_original_writes509 ..).mp ⟨w,ok⟩
  obtain ⟨d,t,a,atTree,inFrame,exact,rowsEq⟩ := proposal
  obtain ⟨safe,kEq,tr,verdict,wt,inp,named,u,whereEq,whereInp⟩ := exact
  let anchor : OriginalSelectedWriteAnchor515 s k lo hi uKey r :=
    ⟨safe,a,u,d,t,kEq,whereEq,inFrame,tr,verdict,wt,inp,named,whereInp⟩
  have exactRows : anchor.rows = rows := rowsEq.symm
  refine ⟨anchor,atTree,exactRows,fun m fit => ?_⟩
  exact the_same_original_anchored_report_means_the_same_selected_value_after_writing515 anchor m fit

theorem any_addressed_exact_report_anchor_is_sufficient_for_an_unchanged_wire516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p)
    (k : G07Key508) (lo hi : EndpointShape508) (uKey : G07UseKey508) (r : Checker408.Result)
    (a : OriginalSelectedWriteAnchor515 s k lo hi uKey r)
    (addressed : OriginalTreeAddressed509 read a.tree) :
    ∃ w, checkPostwriteFlat516 s read (.inr (.selected k lo hi uKey r)) (.inr w) = true :=
  (selected_postwrite_wire_checks_exactly_the_prewrite_addressed_proposals516 ..).mpr
    ⟨a.rows,a.dict,a.tree,a.site,addressed,a.frame,
      ⟨a.safe,a.key,a.originalReportTree,a.originalVerdict,a.originalWrites,a.inputs,a.named,
        a.useSite,a.useKey,a.whereInputs⟩,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
