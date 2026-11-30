import Yulang.GeneralDeclarativeI65I74G21JointTypedSolutionTransport538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

theorem switching_both_actual_original_unfoldings_preserves_precisely_the_typed_models538
    (m : TypedVertexModel538 5) :
    TypedGuardedFits538 bothOriginalRewrites538 m ↔ TypedGuardedFits538 fixtureSorted538 m := by
  have ready := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp
    authored_mixed_recursive_nodes_are_closed_in_their_same_typed_table537
  exact exact_coordinated_rewrites_preserve_the_set_of_typed_solutions538 ready.1
    (independent_native_table_supplies_its_exact_state_registry_at_every_parent538 ready)
    rewiring_two_true_original_equations_is_a_coordinated_typed_rewrite538 m

theorem after_switching_both_original_rows_the_same_concrete_typed_solution_is_still_valid538 :
    TypedGuardedFits538 fixtureSorted538 (canonicalTypedModel538 fixtureSorted538) ∧
    TypedGuardedFits538 bothOriginalRewrites538 (canonicalTypedModel538 fixtureSorted538) := by
  have ready := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp
    authored_mixed_recursive_nodes_are_closed_in_their_same_typed_table537
  have actual := scoped_carrier_supplies_a_genuine_typed_model_of_every_closed_table538 ready.1
  exact ⟨actual,(switching_both_actual_original_unfoldings_preserves_precisely_the_typed_models538 _).mpr actual⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
