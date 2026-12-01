import Yulang.GeneralDeclarativeI65I74G21RawCarrierKindBoundary538

set_option maxHeartbeats 16000000
set_option maxRecDepth 26000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open CommonNominalFullCarrier (Equivalent)
open GeneralDeclarativeI65 (Fits Model)
open Yulang.QuotientObservation471 (Wire)

abbrev fixtureSorted538 : SortedGraph537 5 := fun i => (mixedGraphTable537 i).label

theorem actual_source_fixture_has_a_positive_scoped_carrier_return_and_int_negative538 :
    ReturnsToScopedCarrier538 mixedGraphTable537 0 ∧
    ¬ ReturnsToScopedCarrier538 mixedGraphTable537 4 := by
  have native := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp
    authored_mixed_recursive_nodes_are_closed_in_their_same_typed_table537
  have exact := original_structural_root_returns_but_inspected_int_leaf_does_not537
  exact ⟨(exact_table_return_is_a_nonempty_walk_to_same_scoped_carrier538 native.1 0).mp exact.1,
    fun suspected => exact.2.2.2 ((exact_table_return_is_a_nonempty_walk_to_same_scoped_carrier538 native.1 4).mpr suspected)⟩

theorem distinct_actual_value_names_denote_equivalent_canonical_typed_carrier_vertices538 :
    (mixedGraphTable537 0).exportKey ≠ (mixedGraphTable537 1).exportKey ∧
    Equivalent (sortedCarrier538 fixtureSorted538 0) (sortedCarrier538 fixtureSorted538 1) := by
  refine ⟨by decide +kernel,?_⟩
  have native := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp
    authored_mixed_recursive_nodes_are_closed_in_their_same_typed_table537
  have equality : CommonRoleGraphBisimulation.ObservationallyEqual mixedGraphTable537.graph 0 1 := by
    intro depth
    cases depth <;> rfl
  exact ((closed_typed_graph_equality_exactly_matches_scoped_invariant_carrier_equality538 native.1 0 1).mp equality).2 rfl

theorem real_mixed_original_state_fits_but_its_old_model_values_cannot_have_sorted_row_arguments538 :
    Fits recursiveState537 actualCyclicModel537 ∧
    ∀ m : Model, Fits recursiveState537 m →
      ¬ Equivalent (m.assignment 1).1 (sortedCarrier538 fixtureSorted538 0) := by
  refine ⟨mixed_recursive_source_state_has_an_actual_regular_fitted_model537,?_⟩
  intro m fit
  have known : sameNumberRaw537 ∈ recursiveState537.current.ordinary.equations := List.Mem.head _
  exact ordinary_nominal_equation_model_cannot_equal_a_kind_preserving_carrier_with_a_row538
    (g:=fixtureSorted538) (i:=0) (key:=9) (typed:=primaryEdges537) rfl
    (ord:=0) (target:=2) rfl m.assignment known fit.1.1

theorem aligned_alternative_retains_both_carrier_backed_signed_receipts538 :
    (∃ (k : Nat) (w : Wire 5 k), replaySourceTableWithAlt537 withUncoveredAlternative537
       positions537 mixedGraphTable537 mixedNodeWires537 exactAltWires537 0 w = some true) ∧
    (∃ (k : Nat) (w : Wire 5 k), replaySourceTableWithAlt537 withUncoveredAlternative537
       positions537 mixedGraphTable537 mixedNodeWires537 exactAltWires537 4 w = some false) := by
  have h := exact_alignment_recovers_all_source_definitions_not_just_the_first537.1
  have shape := actual_source_fixture_has_a_positive_scoped_carrier_return_and_int_negative538
  exact ⟨(aligned_all_definition_wire_replays_same_scoped_carrier_walk538 h 0).1.mpr shape.1,
    (aligned_all_definition_wire_replays_same_scoped_carrier_walk538 h 4).2.mpr shape.2⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
