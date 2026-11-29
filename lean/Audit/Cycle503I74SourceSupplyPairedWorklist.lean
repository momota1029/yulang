import Yulang.GeneralDeclarativeI65I74SourceSupplyPairedWorklist503

set_option maxHeartbeats 8000000
namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessLiteral349 (eqExpr)

private def intWord503 : Expr := .primitive (.scalar .int) []
private def written503 : Expr := .record 20 intWord503 (.variable 8)
private def scopeRows503 (label : Nat) : List Equation :=
  [⟨0,.variable 0⟩,⟨0,.variable 3⟩,⟨3,.variable 0⟩,
   ⟨3,.record label (.variable 1) (.variable 8)⟩]
private def isExactExample503 (pair : Expr × Expr) : Bool :=
  eqExpr pair.1 intWord503 && eqExpr pair.2 (.variable 1)

theorem synchronous_probe_search_passes_through_live_cycles_but_never_changes_the_field_action503 :
    (pairedOriginSearch503 (scopeRows503 20) (written503,.variable 0)).any isExactExample503 = true ∧
    (pairedOriginSearch503 (scopeRows503 21) (written503,.variable 0)).any isExactExample503 = false ∧
    (pairedOriginSearch503 [⟨0,.variable 0⟩] (written503,.variable 0)).any isExactExample503 = false :=
  by decide +kernel

theorem two_separately_possible_locations_do_not_certify_different_constructor_actions503 :
    OriginProbe502 [] written503 [.field 20] intWord503 ∧
    OriginProbe502 (scopeRows503 21) (.variable 0) [.field 21] (.variable 1) ∧
    (pairedOriginSearch503 (scopeRows503 21) (written503,.variable 0)).any isExactExample503 = false := by
  exact ⟨.field .here,
    .chase (expr := .variable 3) (by simp only [scopeRows503,List.mem_cons]; exact Or.inr (Or.inl True.intro))
      (.chase (expr := .record 21 (.variable 1) (.variable 8)) (by simp only [scopeRows503,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl True.intro)))) (.field .here)),by decide +kernel⟩

#print axioms every_successful_rigid_step_is_in_its_computable_source_branch_list503
#print axioms a_synchronized_move_recovers_one_actual_action_on_both_sides503
#print axioms common_rigid_reads_create_a_real_synchronized_move503
#print axioms an_existing_raw_chase_does_not_advance_the_written_location503
#print axioms any_paired_graph_path_has_a_shared_exact_written_and_physical_probe503
#print axioms the_first_move_of_a_written_probe_replays_with_no_ordinary_equation503
#print axioms an_empty_written_probe_does_not_change_its_expression503
#print axioms any_two_original_probes_with_same_actions_yield_a_paired_graph_path503
#print axioms every_reached_pair_stays_in_the_independently_bounded_expression_forest503
#print axioms checked_forest_nodes_keep_exactly_the_original_edges_between_them503
#print axioms any_raw_paired_path_lifts_to_the_finite_forest_graph503
#print axioms trimmed_paired_paths_are_still_original_paths503
#print axioms exact_finite_worklist_search_for_all_shared_original_probe_paths503
#print axioms synchronous_probe_search_passes_through_live_cycles_but_never_changes_the_field_action503
#print axioms two_separately_possible_locations_do_not_certify_different_constructor_actions503

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
