import Yulang.GeneralDeclarativeI65I74G21SourceDeclaredLayout538

set_option maxHeartbeats 16000000
set_option maxRecDepth 26000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open CommonDeclaredNominalInspection (Registry)
open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality)

theorem actual_installed_declared_erasure_is_the_same_reference_graph538 :
    erasedDeclaredGraph538 fixtureSorted538 recursiveState537.modes = unusedErasedGraph537 := by
  have each : ∀ i, erasedDeclaredGraph538 fixtureSorted538 recursiveState537.modes i =
      unusedErasedGraph537 i := by decide +kernel
  exact funext each

theorem original_mixed_root_has_a_full_typed_return_but_not_a_declared_unroll_return538 :
    ReturnsInEveryTypedSolution538 mixedGraphTable537 0 ∧
    ¬ DeclaredUnrollReturns538 fixtureSorted538 recursiveState537.modes 0 := by
  have live := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp
    authored_mixed_recursive_nodes_are_closed_in_their_same_typed_table537
  have layout := independent_native_table_supplies_its_exact_state_registry_at_every_parent538 live
  refine ⟨(table_return_is_exactly_the_same_typed_value_in_all_typed_solutions538 live.1 0).mp
    actual_source_fixture_has_a_positive_scoped_carrier_return_and_int_negative538.1,?_⟩
  intro positive
  have actual := (the_erased_graph_returns_exactly_to_equal_finite_declared_value_unrolls538 live.1 layout 0 rfl).mpr positive
  rw [actual_installed_declared_erasure_is_the_same_reference_graph538] at actual
  exact deleting_unused_edges_changes_the_structural_return_answer537.2 actual

theorem both_mechanized_replays_give_opposite_signs_on_the_exact_same_actual_root538 :
    (∃ (k : Nat) (w : Wire 5 k), replayNativeTable537 recursiveState537 positions537
      mixedGraphTable537 mixedNodeWires537 0 w = some true) ∧
    (∃ (k : Nat) (w : Wire 5 k), replayDeclaredUnroll538 recursiveState537 positions537
      mixedGraphTable537 mixedNodeWires537 recursiveState537.modes 0 w = some false) := by
  have live := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp
    authored_mixed_recursive_nodes_are_closed_in_their_same_typed_table537
  have opposite := original_mixed_root_has_a_full_typed_return_but_not_a_declared_unroll_return538
  exact ⟨(original_typed_receipts_replay_both_signs_against_nonvacuous_typed_solutions538 live 0).1.mpr opposite.1,
    (original_source_provenance_suffices_for_exact_declared_comparison_replay538 live 0 rfl).2.mpr opposite.2⟩

def changedVariance538 : Registry :=
  recursiveState537.modes.set 9
    [⟨.row,.covariant⟩,⟨.value,.covariant⟩,⟨.row,.unused⟩,⟨.value,.invariant⟩]

theorem forged_same_kind_registry_changes_an_abstract_walk_but_cannot_mint_a_source_sign538 :
    checkScopedDeclaredRegistry538 fixtureSorted538 changedVariance538 = true ∧
    ReturnsUpToEquality (erasedDeclaredGraph538 fixtureSorted538 changedVariance538) 0 ∧
    ∀ (k : Nat) (w : Wire 5 k), replayDeclaredUnroll538 recursiveState537 positions537
      mixedGraphTable537 mixedNodeWires537 changedVariance538 0 w = none := by
  refine ⟨by decide +kernel,?_,?_⟩
  · refine ⟨1,by decide +kernel,1,.nil _,?_⟩
    intro d
    cases d <;> rfl
  · intro k w
    exact an_unverified_variance_registry_cannot_give_a_declared_unroll_sign538 (by decide +kernel) 0 w

end Yulang.G21OriginalKind535.Actual.Cyclic537
