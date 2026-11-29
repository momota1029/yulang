import Yulang.GeneralDeclarativeI65I74G07DerivedProposal510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Dictionary)

theorem physical_rows_mean_the_exact_targets_of_that_actual_event511 {p : FullProblem} {q : I72.Request}
    (m : I72.Model) (e : Event p.old.state q) :
    (∀ r ∈ originalEventRows509 (p:=p) e, r.Means m) ↔ FixedTargets m e := by
  constructor
  · intro actual i
    have existsRow : (⟨q,e.frame,i,e.outputs i⟩ : RetainedEquation p.state.base) ∈ originalEventRows509 (p:=p) e :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    exact actual _ existsRow
  · intro target r old
    obtain ⟨i,whereAt⟩ := List.mem_ofFn.mp old
    subst r
    exact target i

mutual
def ExactTargetsAtOriginalTree511 {p q d} (m : I72.Model) : OriginalSelectedTree508 p q d → Prop
  | .node e _ kids => FixedTargets m e ∧ ExactTargetsAtOriginalForest511 m kids

def ExactTargetsAtOriginalForest511 {p qs ds} (m : I72.Model) : OriginalSelectedForest508 p qs ds → Prop
  | .nil => True
  | .cons head rest => ExactTargetsAtOriginalTree511 m head ∧ ExactTargetsAtOriginalForest511 m rest
end

mutual
theorem physical_proposal_rows_hold_iff_all_its_actual_node_targets_hold511
    {p q d} (m : I72.Model) (tree : OriginalSelectedTree508 p q d) :
    (∀ row ∈ originalTreeRows509 tree,row.Means m) ↔ ExactTargetsAtOriginalTree511 m tree := by
  cases tree with
  | node e _ kids =>
    simp only [originalTreeRows509,ExactTargetsAtOriginalTree511,List.mem_append,or_imp,forall_and,
      physical_rows_mean_the_exact_targets_of_that_actual_event511,
      physical_forest_rows_hold_iff_all_its_actual_node_targets_hold511 m kids]

theorem physical_forest_rows_hold_iff_all_its_actual_node_targets_hold511
    {p qs ds} (m : I72.Model) (forest : OriginalSelectedForest508 p qs ds) :
    (∀ row ∈ originalForestRows509 forest,row.Means m) ↔ ExactTargetsAtOriginalForest511 m forest := by
  cases forest with
  | nil => simp [originalForestRows509,ExactTargetsAtOriginalForest511]
  | cons h t =>
    simp only [originalForestRows509,ExactTargetsAtOriginalForest511,List.mem_append,or_imp,forall_and,
      physical_proposal_rows_hold_iff_all_its_actual_node_targets_hold511 m h,
      physical_forest_rows_hold_iff_all_its_actual_node_targets_hold511 m t]
end

mutual
theorem the_same_source_tree_has_dictionary_meaning_when_its_actual_targets_hold511
    {p q d} (m : I72.Model) (tree : OriginalSelectedTree508 p q d)
    (fit : Fits p.old.state m) (targets : ExactTargetsAtOriginalTree511 m tree) :
    DictionaryEvidence p.old.state m q d := by
  cases tree with
  | node e selected kids =>
    exact .node e (semantic_node_in_signature _ _ e selected.node m fit) targets.1
      (original_forest_has_dictionary_meaning_when_its_actual_targets_hold511 m kids fit targets.2)

theorem original_forest_has_dictionary_meaning_when_its_actual_targets_hold511
    {p qs ds} (m : I72.Model) (forest : OriginalSelectedForest508 p qs ds)
    (fit : Fits p.old.state m) (targets : ExactTargetsAtOriginalForest511 m forest) :
    DictionaryEvidenceForest p.old.state m qs ds := by
  cases forest with
  | nil => exact .nil
  | cons h t =>
    exact .cons (the_same_source_tree_has_dictionary_meaning_when_its_actual_targets_hold511 m h fit targets.1)
      (original_forest_has_dictionary_meaning_when_its_actual_targets_hold511 m t fit targets.2)
end

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
