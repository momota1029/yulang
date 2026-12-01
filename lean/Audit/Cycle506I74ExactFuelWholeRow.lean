import Yulang.GeneralDeclarativeI65I74WholeRowMixedProducer506
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 22000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ExactFixture506
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open G06Scope498
open G06Scope498.Fixture500

private def wireAt506 (f : Nat) : List G06HeadWire499 :=
  [.ordinary (.direct (.particular 2)),.native 3 4 f]

private def actual506 (alter : Perturbation500) (ps : List Pattern) (f : Nat) : Bool :=
  let p := example500 alter
  (readWholeRowMixedCapture506 p.old.state.core p.old.root.demand.arguments ps (wireAt506 f)).isSome

theorem actual_c500_passes_at_its_old_fuel_without_a_supplied_capture506 :
    actual506 .none declaration500.head 8 = true ∧
      ¬ mixedNativeFuelSufficient506 declaration500.head (wireAt506 8) ∧
      actual506 .none declaration500.head 0 = false ∧
      actual506 .issuer declaration500.head 8 = false ∧
      actual506 .cross declaration500.head 8 = false := by
  exact ⟨by decide +kernel,by
    change ¬ (12 ≤ 8 ∧ True)
    decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- Dropping this atom breaks the supplied historical capture, not the
existential old checker: another valid endpoint is available. -/
theorem damaged_old_capture_can_be_replaced_without_changing_the_old_wire506 :
    checkG06MixedHeadList499 (example500 .bind).old.state.core capture500
      (example500 .bind).old.root.demand.arguments declaration500.head (wireAt506 8) = false ∧
      actual506 .bind declaration500.head 8 = true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

private def shared506 : List Pattern := [.record 20 (.var 106) (.var 8),nativeHead500]

theorem actual_c500_variant_recovers_the_shared_center_from_old_row_itself506 :
    actual506 .none shared506 8 = true := by decide +kernel

private def repeatedOne506 : List Pattern := [.record 20 (.var 14) (.var 14),nativeHead500]

/-- Stored RHS contains different keys 4 and 5; a repeated binder is not
independently instantiated at its two appearances. -/
theorem inconsistent_repeated_claims_cannot_pass_old_mixed_replay506 :
    actual506 .none repeatedOne506 8 = false := by decide +kernel

#print axioms replay_native_fuel_has_same_exact_ordered_leaf_evaluation506
#print axioms replay_native_argument_has_same_exact_ordered_leaf_evaluation506
#print axioms replay_native_argument_forest_has_same_exact_ordered_leaf_evaluation506
#print axioms original_native_leaf_checks_iff_all_original_binding_sources506
#print axioms real_native_replay_bool_equals_the_leaf_check_at_its_actual_fuel506
#print axioms old_mixed_bool_equals_ordinary_and_exact_fuel_native_leaves506
#print axioms exact_fuel_projected_selection_is_a_real_old_check_and_preserves_projection506
#print axioms exact_fuel_projected_mixed_selection_iff_original_compatible_capture506
#print axioms stored_logical_rhs_leaf_names_are_the_ordered_observed_values506
#print axioms stored_logical_rhs_forest_names_are_the_ordered_observed_values506
#print axioms exact_original_logical_rhs_supplies_its_full_ordered_claims506
#print axioms a_consistent_claim_is_read_at_its_exact_projection506
#print axioms original_accepted_whole_rows_reconstruct_every_ordinary_claim506
#print axioms authored_claim_collection_agrees_with_every_old_accepted_capture506
#print axioms whole_row_mixed_search_is_unconditionally_sound_on_fixed_original_wires506
#print axioms whole_row_mixed_search_is_exact_without_a_supplied_ordinary_fallback506
#print axioms actual_c500_passes_at_its_old_fuel_without_a_supplied_capture506
#print axioms damaged_old_capture_can_be_replaced_without_changing_the_old_wire506
#print axioms actual_c500_variant_recovers_the_shared_center_from_old_row_itself506
#print axioms inconsistent_repeated_claims_cannot_pass_old_mixed_replay506

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ExactFixture506
