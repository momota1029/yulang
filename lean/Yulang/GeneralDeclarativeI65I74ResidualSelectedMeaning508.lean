import Yulang.GeneralDeclarativeI65I74ResidualEnvelope508
import Yulang.GeneralDeclarativeI65I72TypedTargetRows403

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CommonRoleOutermostResolver (Dictionary)

def ActualFixedRowsAt508 {p : FullProblem} {q : I72.Request} (event : Event p.old.state q) : Prop :=
  (∀ i : Fin q.demand.outputs.length,
    (⟨q,event.frame,i,event.outputs i⟩ : RetainedEquation p.state.base) ∈ p.state.retained) ∨
    RetainedTypedValueRows403 event

mutual
def ActualFixedRowsTree508 {p q d} : OriginalSelectedTree508 p q d → Prop
  | .node e _ kids => ActualFixedRowsAt508 e ∧ ActualFixedRowsForest508 kids

def ActualFixedRowsForest508 {p qs ds} : OriginalSelectedForest508 p qs ds → Prop
  | .nil => True
  | .cons one rest => ActualFixedRowsTree508 one ∧ ActualFixedRowsForest508 rest
end

theorem exact_original_retained_rows_provide_the_fixed_targets508
    {p : FullProblem} {q : I72.Request} (e : Event p.old.state q) (known : ActualFixedRowsAt508 e)
    (m : I72.Model) (fit : FitsFull p.state m) : FixedTargets m e := by
  rcases known with typed | ordinary
  · intro i
    exact fit.2 ⟨q,e.frame,i,e.outputs i⟩ (typed i)
  · exact retained_typed_rows_satisfy_fixed_targets403 ordinary m fit.1

mutual
theorem original_residual_selection_tree_has_same_model_dictionary_when_retained508
    {p q d} (tree : OriginalSelectedTree508 p q d) (known : ActualFixedRowsTree508 tree)
    (m : I72.Model) (fit : FitsFull p.state m) :
    DictionaryEvidence p.old.state m q d := by
  cases tree with
  | node e picked kids =>
    exact .node e (semantic_node_in_signature _ _ e picked.node m fit.1)
      (exact_original_retained_rows_provide_the_fixed_targets508 e known.1 m fit)
      (original_residual_selection_forest_has_same_model_dictionary_when_retained508 kids known.2 m fit)

theorem original_residual_selection_forest_has_same_model_dictionary_when_retained508
    {p qs ds} (forest : OriginalSelectedForest508 p qs ds) (known : ActualFixedRowsForest508 forest)
    (m : I72.Model) (fit : FitsFull p.state m) :
    DictionaryEvidenceForest p.old.state m qs ds := by
  cases forest with
  | nil => exact .nil
  | cons a rest =>
    exact .cons
      (original_residual_selection_tree_has_same_model_dictionary_when_retained508 a known.1 m fit)
      (original_residual_selection_forest_has_same_model_dictionary_when_retained508 rest known.2 m fit)
end

/-- All the model-side facts in a selected residual follow for the
very same event tree when fixed targets are independently retained.
This does not construct a selected tree from G07 wire data. -/
theorem selected_residual_meaning_from_original_tree_and_exact_retention508
    {p : FullProblem} {s : SourceLedger502 p} {k lo hi atUse r} {a : OriginalResidualSite508 p}
    (u : OriginalResidualUse508 a) (d : Dictionary) (tree : OriginalSelectedTree508 p p.old.root d)
    (same : a.key = k ∧ u.key = atUse ∧ tree.frame = a.frame ∧
      r.tree = GeneralDeclarativeWitnessTree349.dictionaryTree d ∧ r.verdict = .selected d ∧
      r.writes = exactTreeWrites508 tree)
    (source : ResidualInputs508 s a lo hi) (named : OriginalNamedSubtraction508 s a lo hi)
    (whereInputs : G07WhereInputs508 u) (kept : ActualFixedRowsTree508 tree)
    (m : I72.Model) (fit : FitsFull p.state m) :
    ExactResidualEvidence508 p s m (.selected k lo hi atUse r) := by
  obtain ⟨kEq,useEq,frameEq,treeEq,verdict,writes⟩ := same
  exact ⟨a,u,d,tree,kEq,useEq,frameEq,treeEq,verdict,writes,
    exact_residual_value_and_interval_do_not_invent_a_center_row508 source m fit.1,
    fun mode => original_named_split_preserves_each_old_actual_capture_in_all_models508 named m fit.1 mode,
    (actual_where_child_keeps_its_ordinal_and_its_same_model_meaning508 u whereInputs m fit.1).2,
    original_residual_selection_tree_has_same_model_dictionary_when_retained508 tree kept m fit⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
