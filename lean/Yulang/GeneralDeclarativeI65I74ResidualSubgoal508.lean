import Yulang.GeneralDeclarativeI65I74ResidualSelectedMeaning508
import Yulang.GeneralDeclarativeI65I74ResidualWhereReceipt508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CommonRoleOutermostResolver (Dictionary)

def OnValueOrRaw508 : G07Report508 → Prop
  | .rawRoot | .values .. => True
  | .selected .. => False

/-- Complete acceptance and all-fit semantics on the two executable
report lanes of the unchanged G07 contract. -/
theorem the_raw_and_value_lanes_meet_the_original_contract508
    {p : FullProblem} (s : SourceLedger502 p) (r : G07Report508)
    (inScope : OnValueOrRaw508 r) :
    ((∃ w, checkResidualScope508 s (.inr r) (.inr w) = true) ↔ ExactResidualReport508 p s r) ∧
    (∀ w, checkResidualScope508 s (.inr r) (.inr w) = true →
      ∀ m, FitsFull p.state m → ExactResidualEvidence508 p s m r) := by
  cases r with
  | rawRoot =>
    refine ⟨residual_scope_raw_iff_original_root_cycle508 s,?_⟩
    intro w checked _ _
    exact (residual_scope_raw_iff_original_root_cycle508 s).mp ⟨w,checked⟩
  | values k lo hi => exact ⟨residual_value_envelope_iff_original_receipt508 s k lo hi,
      fun w checked m fit => residual_value_envelope_has_the_same_meaning_in_all_full_fits508 s k lo hi w checked m fit⟩
  | selected => exact False.elim inScope

mutual
def NoOriginalOutputsTree508 {p q d} : OriginalSelectedTree508 p q d → Prop
  | .node (q := atRequest) _ _ kids =>
    atRequest.demand.outputs = [] ∧ NoOriginalOutputsForest508 kids

def NoOriginalOutputsForest508 {p qs ds} : OriginalSelectedForest508 p qs ds → Prop
  | .nil => True
  | .cons a rest => NoOriginalOutputsTree508 a ∧ NoOriginalOutputsForest508 rest
end

mutual
theorem outputless_original_residual_tree_needs_no_retention508 {p q d}
    (t : OriginalSelectedTree508 p q d) (none : NoOriginalOutputsTree508 t) : ActualFixedRowsTree508 t := by
  cases t with
  | node e picked kids =>
    refine ⟨.inl ?_,outputless_original_residual_forest_needs_no_retention508 kids none.2⟩
    intro i
    have lengthZero : q.demand.outputs.length = 0 := congrArg List.length none.1
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt lengthZero))

theorem outputless_original_residual_forest_needs_no_retention508 {p qs ds}
    (t : OriginalSelectedForest508 p qs ds) (none : NoOriginalOutputsForest508 t) : ActualFixedRowsForest508 t := by
  cases t with
  | nil => exact True.intro
  | cons one rest =>
    exact ⟨outputless_original_residual_tree_needs_no_retention508 one none.1,
      outputless_original_residual_forest_needs_no_retention508 rest none.2⟩
end

theorem a_given_outputless_original_residual_tree_has_dictionary_meaning508 {p q d}
    (t : OriginalSelectedTree508 p q d) (none : NoOriginalOutputsTree508 t)
    (m : I72.Model) (fit : FitsFull p.state m) : DictionaryEvidence p.old.state m q d :=
  original_residual_selection_tree_has_same_model_dictionary_when_retained508 t
    (outputless_original_residual_tree_needs_no_retention508 t none) m fit

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
