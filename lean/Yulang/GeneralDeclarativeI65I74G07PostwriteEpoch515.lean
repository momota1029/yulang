import Yulang.GeneralDeclarativeI65I74G07PostWriteScope509
import Yulang.GeneralDeclarativeI65I74G07RetainedTwin509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 SourceSupply507)
open CommonRoleOutermostResolver (Dictionary)
open Checker408 (Result)

structure OriginalSelectedWriteAnchor515 {p : FullProblem} (s : SourceLedger502 p)
    (k : G07Key508) (lo hi : EndpointShape508) (uKey : G07UseKey508) (r : Result) where
  safe : ¬ RootCycle p.old.state p.old.root
  site : OriginalResidualSite508 p
  useSite : OriginalResidualUse508 site
  dict : Dictionary
  tree : OriginalSelectedTree508 p p.old.root dict
  key : site.key = k
  useKey : useSite.key = uKey
  frame : tree.frame = site.frame
  originalReportTree : r.tree = GeneralDeclarativeWitnessTree349.dictionaryTree dict
  originalVerdict : r.verdict = .selected dict
  originalWrites : r.writes = exactTreeWrites508 tree
  inputs : ResidualInputs508 s site lo hi
  named : OriginalNamedSubtraction508 s site lo hi
  whereInputs : G07WhereInputs508 useSite

def OriginalSelectedWriteAnchor515.rows {p s k lo hi uKey r}
    (a : OriginalSelectedWriteAnchor515 (p := p) s k lo hi uKey r) :
    List (RetainedEquation p.state.base) :=
  originalTreeRows509 a.tree

def OriginalSelectedWriteAnchor515.post {p s k lo hi uKey r}
    (a : OriginalSelectedWriteAnchor515 (p := p) s k lo hi uKey r) : FullProblem :=
  appendExactRows509 p a.rows

def AllFitAtOriginalWriteEpoch515 (p : FullProblem) (s : SourceLedger502 p) :
    G07Report508 → Prop
  | .selected k lo hi uKey r =>
    ∃ a : OriginalSelectedWriteAnchor515 s k lo hi uKey r,
      ∀ m, FitsFull a.post.state m →
        ExactResidualEvidence508 a.post (appendSourceLedger509 a.rows s) m
          (.selected k lo hi uKey r)
  | .rawRoot => ∀ m, FitsFull p.state m → ExactResidualEvidence508 p s m .rawRoot
  | .values k lo hi => ∀ m, FitsFull p.state m → ExactResidualEvidence508 p s m (.values k lo hi)

/-- Fixed replacement subject to I-104. The original source judgment
and literal ordered writes are checked at the prewrite scope. Only the
selected all-fit interpretation changes epoch. This is not a theorem. -/
def G07Goal515 : Prop :=
  SourceSupply507 → ∀ p : FullProblem,
    ∃ check : SourceLedger502 p → Sum Flat481.FlatReport G07Report508 →
        Sum Flat481.FlatWitness G07Wire508 → Bool,
      (∀ s r w, check s (.inl r) (.inl w) = Flat481.check_full_flat p r w) ∧
      (∀ s r g w v, check s (.inl r) (.inr v) = false ∧ check s (.inr g) (.inl w) = false) ∧
      (∀ s, (∃ w, check s (.inr .rawRoot) (.inr w) = true) ↔ RootCycle p.old.state p.old.root) ∧
      (∀ s r w, RootCycle p.old.state p.old.root → r ≠ .rawRoot → check s (.inr r) (.inr w) = false) ∧
      ∀ s r,
        (∀ w, check s (.inr r) (.inr w) = true →
          ExactResidualReport508 p s r ∧ AllFitAtOriginalWriteEpoch515 p s r) ∧
        (ExactResidualReport508 p s r → ∃ w, check s (.inr r) (.inr w) = true)

theorem anchor_uses_the_actual_literal_rows_in_the_original_order515
    {p s k lo hi uKey r} (a : OriginalSelectedWriteAnchor515 (p := p) s k lo hi uKey r) :
    a.rows.map decodeRowWrite509 = r.writes ∧ a.post.old = p.old := by
  exact ⟨(physical_tree_rows_reencode_the_exact_preorder_writes509 a.tree).trans a.originalWrites.symm,rfl⟩

theorem the_same_original_anchored_report_means_the_same_selected_value_after_writing515
    {p s k lo hi uKey r} (a : OriginalSelectedWriteAnchor515 (p := p) s k lo hi uKey r)
    (m : I72.Model) (fit : FitsFull a.post.state m) :
    ExactResidualEvidence508 a.post (appendSourceLedger509 a.rows s) m
      (.selected k lo hi uKey r) := by
  let t := a.tree
  let moved := moveSelectedTree509 a.rows t
  have retained : ExactRetainedResidualReport509 a.post (appendSourceLedger509 a.rows s)
      (.selected k lo hi uKey r) := by
    refine ⟨a.safe,appendValueSite509 a.rows a.site,appendActualUse509 a.rows a.useSite,
      a.dict,moved,a.key,a.useKey,(moved_tree_does_not_change_the_original_selected_frame509 a.rows t).trans a.frame,
      a.originalReportTree,a.originalVerdict,
      a.originalWrites.trans (moved_tree_reports_the_very_same_ordered_writes509 a.rows t).symm,
      adding_typed_outputs_keeps_the_original_residual_reads509 a.rows a.inputs,a.named,a.whereInputs,?_⟩
    apply every_inserted_actual_tree_row_provides_its_same_target509
    intro row present
    change row ∈ p.state.retained ++ a.rows
    apply List.mem_append_right
    change row ∈ originalTreeRows509 (moveSelectedTree509 a.rows t) at present
    rwa [moving_tree_preserves_original_physical_rows509 a.rows t] at present
  exact every_independently_retained_report_has_meaning_in_all_full_fits509 _ _ retained m fit

theorem the_selected_epoch_meaning_comes_from_the_original_source_report515
    {p : FullProblem} (s : SourceLedger502 p) (k : G07Key508)
    (lo hi : EndpointShape508) (uKey : G07UseKey508) (r : Result)
    (original : ExactResidualReport508 p s (.selected k lo hi uKey r)) :
    AllFitAtOriginalWriteEpoch515 p s (.selected k lo hi uKey r) := by
  obtain ⟨safe,a,u,d,t,key,useKey,frame,tr,verdict,writes,inputs,named,whereInputs⟩ := original
  let anchor : OriginalSelectedWriteAnchor515 s k lo hi uKey r :=
    ⟨safe,a,u,d,t,key,useKey,frame,tr,verdict,writes,inputs,named,whereInputs⟩
  exact ⟨anchor, the_same_original_anchored_report_means_the_same_selected_value_after_writing515 anchor⟩

namespace Counterexample509

def oldC509WriteAnchor515 : OriginalSelectedWriteAnchor515 ledger509 site509.key
    originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 :=
  ⟨rootSafe509,site509,actualUse509,fullDict509,selectedTree509,rfl,rfl,rfl,rfl,rfl,rfl,
    actual_residual_values_are_independently_backed509,
    actual_named_where_of_the_counterexample_is_independent509.1,
    actual_named_where_of_the_counterexample_is_independent509.2⟩

theorem C509_is_not_a_counterexample_to_the_new_selected_epoch_and_the_postfits_are_nonempty515 :
    FitsFull problem509.state (model509 .str) ∧
    ¬ FitsFull oldC509WriteAnchor515.post.state (model509 .str) ∧
    FitsFull oldC509WriteAnchor515.post.state (model509 .int) ∧
    AllFitAtOriginalWriteEpoch515 problem509 ledger509 selectedReport509 := by
  exact ⟨both_target_assignments_fit_the_full_snapshot_with_no_retention509 .str,
    the_str_countermodel_no_longer_fits_after_its_original_row_is_written509,
    the_int_twin_model_really_fits_after_materialization509,
    ⟨oldC509WriteAnchor515,
      the_same_original_anchored_report_means_the_same_selected_value_after_writing515 oldC509WriteAnchor515⟩⟩

end Counterexample509
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
