import Yulang.GeneralDeclarativeI65I74G11ActualChildOutputPostfit525

set_option maxHeartbeats 62000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open CommonNominalFullCarrier (Ty)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open GeneralDictionaryInspectionHeads215 (tag_subtype tagged_nominal tagged_scalar)
open ResidualScope508 (actualWriteEquation509)

/-- This model satisfies all three genuine parent constraints, including
the parent reading the child's assigned variable. It is ruled out only
by the actual fourth row from the literal where child. -/
theorem forgetting_the_child_write_would_retain_a_wrong_model_that_already_fits_all_parent_writes525 :
    FitsFull bothOutputProblem525.state (fullOutputModel525 (.base .bool) (.base .bool)) ∧
    (∀ w ∈ expectedFlowWrites525.take 3,
      PhysicalWriteMeans525 (fullOutputModel525 (.base .bool) (.base .bool)) w) ∧
    ¬ PhysicalWriteMeans525 (fullOutputModel525 (.base .bool) (.base .bool)) expectedChildOutWrite525 := by
  refine ⟨actual_parent_and_where_child_targets_are_not_presupposed_by_the_original_input525 _ _,?_,?_⟩
  · intro w mem
    change w ∈ [expectedFlow0Write525,_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨.base .bool,rfl,eqv_refl _⟩
    · exact ⟨compoundActualOutputTy525,rfl,eqv_refl _⟩
    · exact ⟨compoundActualOutputTy525,rfl,eqv_refl _⟩
  · rintro ⟨ty,equation,equal⟩
    have other := (parent_RHS_reads_the_where_child_slot_but_only_the_child_write_fixes_its_declaration_type525
      (.base .bool) (.base .bool)).2
    have atValue : ty = actualChildNominalTy525 := congrArg Prod.snd (Option.some.inj (equation.symm.trans other))
    subst ty
    have bad := tag_subtype (tagged_scalar .bool) (tagged_nominal 90 []) equal.1
    cases bad

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
