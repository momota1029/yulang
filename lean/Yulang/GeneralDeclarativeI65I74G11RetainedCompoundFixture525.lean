import Yulang.GeneralDeclarativeI65I74G11OriginalReportPostfit525
import Yulang.GeneralDeclarativeI65I74G11ComputedCompound525
import Yulang.GeneralDeclarativeI65I74G11CompoundModel525

set_option maxHeartbeats 67000000
set_option maxRecDepth 59000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open WholeMerge517 WholeMerge517.Fixture
open ResidualScope508 (appendExactRows509 decodeRowWrite509 actualWriteEquation509
  appending_original_target_rows_keeps_all_old_constraints509 exact_physical_write_denotes_the_original_typed_row509)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open CommonNominalFullCarrier (Ty)

def earlierCompoundFirstRow525 : RetainedEquation (compoundState525 false) :=
  let i : Fin compoundRequest525.demand.outputs.length := ⟨0,by decide +kernel⟩
  ⟨compoundRequest525,compoundFrame525,i,(readOriginalNamedOutput518 (s := compoundState525 false)
    compoundFrame525 compound_decl_is_identified525 i).get (by decide +kernel)⟩

def previouslyRetainedCompound525 := appendExactRows509 (compoundProblem525 false) [earlierCompoundFirstRow525]
def enrichedFromPriorCompound525 := enrichFullProblem525 previouslyRetainedCompound525 (sourceExplicitAtlas525 compoundFrame525)

theorem the_prior_compound_atlas_can_be_extended_without_touching_its_existing_physical_write525 :
    (produceExplicitRows525 (p := previouslyRetainedCompound525) compoundFrame525
      compound_decl_is_identified525).isSome = false ∧
    ((produceExplicitRows525 (p := enrichedFromPriorCompound525) compoundFrame525
      compound_decl_is_identified525).map (fun rows => WhereAssociated432.compareWrites432
        (rows.map decodeRowWrite509) expectedCompoundWrites525)) = some true ∧
    WhereAssociated432.compareWrites432 (enrichedFromPriorCompound525.state.retained.map decodeRowWrite509)
      [literalOuterMixedWrite520] = true := by
  decide +kernel

theorem the_initial_retained_constraint_is_required_before_and_after_compiling_the_remaining_RHS525
    (t81 t82 : Ty) :
    FitsFull previouslyRetainedCompound525.state (compoundModel525 fixtureWholeTy517 t81 t82) ∧
    FitsFull enrichedFromPriorCompound525.state (compoundModel525 fixtureWholeTy517 t81 t82) := by
  have prior : FitsFull previouslyRetainedCompound525.state (compoundModel525 fixtureWholeTy517 t81 t82) := by
    apply (appending_original_target_rows_keeps_all_old_constraints509 ..).mpr
    refine ⟨?_,?_⟩
    · refine ⟨(every_choice_at_the_three_exact_targets_is_a_genuine_prefit_for_the_same_source525
        fixtureWholeTy517 t81 t82).1,?_⟩
      intro r member
      cases member
    · intro r mem
      obtain rfl := List.mem_singleton.mp mem
      have physical : decodeRowWrite509 earlierCompoundFirstRow525 = literalOuterMixedWrite520 := by
        apply (ExplicitPick419.eq_write419 ..).mp
        decide +kernel
      refine ⟨fixtureWholeTy517,?_,eqv_refl _⟩
      rw [←exact_physical_write_denotes_the_original_typed_row509,physical]
      rfl
  exact ⟨prior,(making_typed_output_annotations_available_does_not_change_any_fitting_model525 ..).mpr prior⟩

theorem the_same_three_evaluated_writes_are_a_possible_postfit_of_the_original_nonempty_retained_state525 :
    ∃ rows : List (RetainedEquation enrichedFromPriorCompound525.old.state),
      produceExplicitRows525 (p := enrichedFromPriorCompound525) compoundFrame525 compound_decl_is_identified525 = some rows ∧
      rows.map decodeRowWrite509 = expectedCompoundWrites525 ∧
      FitsFull (appendExactRows509 enrichedFromPriorCompound525 rows).state
        (compoundModel525 fixtureWholeTy517 compoundActualOutputTy525 compoundActualOutputTy525) := by
  obtain ⟨rows,compiled,matchWire⟩ := Option.map_eq_some_iff.mp
    the_prior_compound_atlas_can_be_extended_without_touching_its_existing_physical_write525.2.1
  have exact := (WhereAssociated432.compare_writes_exact432 ..).mp matchWire
  refine ⟨rows,compiled,exact,?_⟩
  apply (append_enriched_exact_rows_is_equivalent_to_old_fits_and_their_original_encoded_equalities525 ..).mpr
  refine ⟨(the_initial_retained_constraint_is_required_before_and_after_compiling_the_remaining_RHS525 _ _).1,?_⟩
  rw [exact,←the_actual_compound_rows_decode_to_the_exact_independent_three_address_report525]
  intro w stored
  obtain ⟨r,here,rfl⟩ := List.mem_map.mp stored
  exact (physical_explicit_write_means_the_same_equality_as_the_original_typed_row525 ..).mpr
    (((appending_original_target_rows_keeps_all_old_constraints509 ..).mp
      one_model_fits_all_three_typed_compound_writes_after_they_are_actually_applied525).2 r here)

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
