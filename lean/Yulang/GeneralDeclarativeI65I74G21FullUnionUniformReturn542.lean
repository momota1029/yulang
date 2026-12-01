import Yulang.GeneralDeclarativeI65I74G21FullUnionOriginalReplay542

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open CommonRoleRegularGraph (successors)

theorem with_original_union_constraints_per_model_returns_and_one_uniform_return_are_equivalent542
    {s : State} {seed : Model} {cs} {table : RowAwareTable539 n}
    (read : compileOriginalFullUnionFrame542 s = some cs) (old : Fits s seed)
    (kinded : RowAwareKinds539 table) (root : Fin n) :
    SameActualWalkForEveryFit539 s table root ↔
      ∀ (m : Model), Fits s m →
        ReturnsInInterpretedRows539 table (originalUnionColors542 cs table) (RowsOfOldModel539 m) root := by
  constructor
  · rintro ⟨child,edge,last,walk,all⟩ m fit
    have next : successors (commonRowGraph539 s table) =
        successors (rowAwareGraph539 table (originalUnionColors542 cs table)) :=
      funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table _ _)
    change child ∈ successors (commonRowGraph539 s table) root at edge
    change FiniteWorklist.Path (successors (commonRowGraph539 s table)) child last at walk
    rw [next] at edge walk
    exact ⟨child,edge,last,walk,all m fit⟩
  · intro all
    let witness := selectedFullUnionFit542 s seed cs (knownRowNames539 table)
    have fit : Fits s witness :=
      the_finite_union_separator_rebuilds_one_actual_fitting_source_model542 read old _
    have exactColors := actual_original_source_rows_realize_the_union_colors_of_every_listed_vertex542 s seed cs table
    exact (original_full_union_graph_return_is_the_same_actual_return_for_all_fits542
      read old kinded root).mp
      ((when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
        kinded exactColors root).mpr (all witness fit))

end Yulang.G21OriginalKind535
