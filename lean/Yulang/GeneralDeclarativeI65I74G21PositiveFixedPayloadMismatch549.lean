import Yulang.GeneralDeclarativeI65I74G21ResolvedBindingEvidence549
import Yulang.GeneralDeclarativeI65I74G21OriginalCapturedFrameExact545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model)
open GeneralDeclarativeWitnessDeclaredState357 (evaluate)
open Core.PresenceGeneration (TyTerm)

theorem the_written_fixed_arrow_equality_requires_both_original_endpoint_representations
    (k : CapturedArrow) (b : ResolvedArrowBinding) {seed m : AuthoredAssignment541}
    (binding : (seed k.valueName).1 = b.meaning) (keep : remainValues seed m)
    (same : authoredCanonicalValue540 m k.before = authoredCanonicalValue540 m k.after) :
    b.inputType.meaning = k.domain.eval CommonNominalFullCarrier.model m ∧
    b.outputType.meaning = k.codomain.eval CommonNominalFullCarrier.model m := by
  have val : (m k.valueName).1 = b.meaning := (keep _).symm.trans binding
  simp only [authoredCanonicalValue540,CapturedArrow.before,CapturedArrow.after,List.map_cons,List.map_nil,evaluate,
    GeneralDeclarativeWitnessDeclaredState357.Value.mk.injEq,true_and,List.cons.injEq,Sum.inl.injEq,TyTerm.eval] at same
  rw [val] at same
  have fields := CommonNominalSyntax.Layer.arrow.inj same.1
  exact ⟨CommonNominalSyntax.State.node.inj fields.1,
    CommonNominalSyntax.State.node.inj fields.2.2.1⟩

theorem a_certified_unequal_original_endpoint_rules_out_every_original_fitting_model
    (s : State) (seed : Model) (k : CapturedArrow) (b : ResolvedArrowBinding)
    (binding : (seed.assignment k.valueName).1 = b.meaning)
    (left : k.before ∈ s.current.visible) (right : k.after ∈ s.current.visible)
    (bad : (b.inputType.meaning ≠ k.domain.eval CommonNominalFullCarrier.model seed.assignment ∧
       valueHasNoWrittenRowVariables543 k.domain = true) ∨
      (b.outputType.meaning ≠ k.codomain.eval CommonNominalFullCarrier.model seed.assignment ∧
       valueHasNoWrittenRowVariables543 k.codomain = true)) :
    ¬ ∃ m, ScopedFit s seed m := by
  rintro ⟨m,fit⟩
  have same := an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _
    m.authoredValues fit.1.1.2 k.before left k.after right rfl
  have must := the_written_fixed_arrow_equality_requires_both_original_endpoint_representations k b binding fit.2 same
  rcases bad with ⟨nei,hi⟩|⟨neo,ho⟩
  · exact nei (must.1.trans (a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543
      seed.assignment m.assignment fit.2 k.domain hi).symm)
  · exact neo (must.2.trans (a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543
      seed.assignment m.assignment fit.2 k.codomain ho).symm)

end Yulang.G21OriginalKind535.FixedEffect545
