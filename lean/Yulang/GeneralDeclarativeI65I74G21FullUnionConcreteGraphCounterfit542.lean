import Yulang.GeneralDeclarativeI65I74G21FullUnionOriginalReplay542

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire)

theorem a_negative_original_union_graph_certificate_constructs_one_actual_no_return_fit542
    {s : State} {seed : Model} {cs} {pos : Positions p} {table : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n}
    (read : compileOriginalFullUnionFrame542 s = some cs) (old : Fits s seed)
    (source : checkRowAwareTable539 s pos table wires = true) (root : Fin n)
    {k : Nat} {cert : Wire n k}
    (bad : replayOriginalFullUnion542 s pos table wires root cert = some false) :
    let counter := selectedFullUnionFit542 s seed cs (knownRowNames539 table)
    Fits s counter ∧ ¬ ReturnsInInterpretedRows539 table (originalUnionColors542 cs table)
      (RowsOfOldModel539 counter) root := by
  let counter := selectedFullUnionFit542 s seed cs (knownRowNames539 table)
  have kinded := authentic_row_aware_topology_preserves_every_child_kind539 source
  have no := (original_read_only_union_replay_has_both_exact_signs_with_a_real_source_fit542
    read old source root).2.mp ⟨k,cert,bad⟩
  refine ⟨the_finite_union_separator_rebuilds_one_actual_fitting_source_model542 read old _,?_⟩
  intro returns
  have eqColors := actual_original_source_rows_realize_the_union_colors_of_every_listed_vertex542 s seed cs table
  exact no ((original_full_union_graph_return_is_the_same_actual_return_for_all_fits542
    read old kinded root).mp
    ((when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
      kinded eqColors root).mpr returns))

theorem any_original_no_return_fit_yields_a_finite_negative_union_certificate542
    {s : State} {seed : Model} {cs} {pos : Positions p} {table : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n}
    (read : compileOriginalFullUnionFrame542 s = some cs) (old : Fits s seed)
    (source : checkRowAwareTable539 s pos table wires = true) (root : Fin n)
    {badModel : Model} (fit : Fits s badModel)
    (noReturn : ¬ ReturnsInInterpretedRows539 table (originalUnionColors542 cs table)
      (RowsOfOldModel539 badModel) root) :
    ∃ (k : Nat) (cert : Wire n k), replayOriginalFullUnion542 s pos table wires root cert = some false := by
  apply (original_read_only_union_replay_has_both_exact_signs_with_a_real_source_fit542 read old source root).2.mpr
  rintro ⟨child,hChild,last,walk,all⟩
  have next : CommonRoleRegularGraph.successors (commonRowGraph539 s table) =
      CommonRoleRegularGraph.successors (rowAwareGraph539 table (originalUnionColors542 cs table)) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table _ _)
  change child ∈ CommonRoleRegularGraph.successors (commonRowGraph539 s table) root at hChild
  change FiniteWorklist.Path (CommonRoleRegularGraph.successors (commonRowGraph539 s table)) child last at walk
  rw [next] at hChild walk
  exact noReturn ⟨child,hChild,last,walk,all badModel fit⟩

end Yulang.G21OriginalKind535
