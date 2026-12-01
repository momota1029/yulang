import Yulang.GeneralDeclarativeI65I74G21UniformOldFitReturn539

set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom)
open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (Relation checkBisimulation check_bisimulation_exact bisimulation_observations)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality)

def changeOnlyRichRowConstraints539 (rows : List (Atom Nat)) : State :=
  replaceOrdinary536 sourceWithDifferentRowVertices539
    {sourceWithDifferentRowVertices539.current.ordinary with normal := ⟨rows,[]⟩}

theorem rich_split_source_has_an_old_fit_for_every_independently_allowed_unary_row_assignment539
    (rows : List (Atom Nat)) (pure : PureAuthoredAtoms539 rows)
    (r : RowAssignment539) (allowed : FitsUnaryRowSlice539 rows r) :
    Fits (changeOnlyRichRowConstraints539 rows) (oldFixtureModelWithDifferentRowVertices539 r) := by
  have initial := any_allowed_rich_row_assignment_preserves_a_full_old_fitting_model_here539
    (fun _ => Common.rowEmpty) (Common.rowLe_refl _)
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro atom known
    change atom ∈ rows at known
    obtain ⟨a,b,rfl⟩ := pure atom known
    obtain ⟨ord,reached⟩ := List.getElem?_of_mem known
    have belongs := allowed ord a b reached
    cases a <;> cases b <;> exact belongs
  · intro _ bad; cases bad
  · intro raw known
    exact initial.1.1.2 raw known
  · intro _ bad; cases bad
  · exact initial.2

theorem both_actual_rich_source_variants_realize_the_same_simultaneous_separator_construction539
    (edges : List (Nat × Nat)) :
    RealizesUnarySeparator539 (changeOnlyRichRowConstraints539 (namedRowsOnly539 edges)) := by
  refine ⟨oldFixtureModelWithDifferentRowVertices539 (universalSeparatingRows539 (namedRowsOnly539 edges)),?_,rfl⟩
  exact rich_split_source_has_an_old_fit_for_every_independently_allowed_unary_row_assignment539
    (namedRowsOnly539 edges) (plain_named_row_inclusions_have_no_nontyped_ordinary_atoms539 edges) _
    (one_row_assignment_simultaneously_realizes_every_nonforced_origin539 (namedRowsOnly539 edges))

def forcedRichRowsState539 : State :=
  changeOnlyRichRowConstraints539 (namedRowsOnly539 [(5,13),(13,5)])

theorem adding_the_actual_reverse_constraint_preserves_source_topology_and_really_forces_the_rows539 :
    checkRowAwareTable539 forcedRichRowsState539 positions537 differentRowTopology539 differentRowWires539 = true ∧
    computeSourceNamedRowEquality539 sourceWithDifferentRowVertices539
      positions537 originalEffect539 secondOriginalRow539 = some false ∧
    computeSourceNamedRowEquality539 forcedRichRowsState539
      positions537 originalEffect539 secondOriginalRow539 = some true := by
  decide +kernel

theorem one_way_row_fit_has_no_return_valid_in_every_old_model_even_though_one_model_returns539 :
    ¬ SameActualWalkForEveryFit539 sourceWithDifferentRowVertices539 differentRowTopology539 0 := by
  rintro ⟨child,edge,last,walk,claim⟩
  have actualFit := the_same_real_source_has_one_equal_nonempty_model_and_one_separating_row_model539.2.1
  have interpreted := claim _ actualFit
  have sameTopology :
      successors (commonRowGraph539 sourceWithDifferentRowVertices539 differentRowTopology539) =
      successors (rowAwareGraph539 differentRowTopology539 separateNamedColors539) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 differentRowTopology539 _ _)
  change child ∈ successors (commonRowGraph539 sourceWithDifferentRowVertices539 differentRowTopology539) 0 at edge
  change FiniteWorklist.Path
    (successors (commonRowGraph539 sourceWithDifferentRowVertices539 differentRowTopology539)) child last at walk
  rw [sameTopology] at edge walk
  have meaning : ReturnsInInterpretedRows539 differentRowTopology539 separateNamedColors539 separatedActualRows539 0 :=
    ⟨child,edge,last,walk,interpreted⟩
  have bridge := when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
    (authentic_row_aware_topology_preserves_every_child_kind539
      the_source_backed_symbolic_topology_retains_three_separate_actual_effect_names539)
    the_two_distinct_model_row_colors_prove_distinct_rows_not_just_distinct_names539 0
  exact when_the_actual_active_effect_rows_separate_the_original_root_has_no_quotient_return539 (bridge.mpr meaning)

theorem authentic_mutual_rows_give_the_same_nonempty_return_walk_across_all_fits539 :
    SameActualWalkForEveryFit539 forcedRichRowsState539 differentRowTopology539 0 := by
  have sourced := adding_the_actual_reverse_constraint_preserves_source_topology_and_really_forces_the_rows539.1
  have lift := both_actual_rich_source_variants_realize_the_same_simultaneous_separator_construction539 [(5,13),(13,5)]
  apply (all_fit_quotient_return_exactly_means_one_actual_walk_for_all_old_fits539
    (authentic_row_aware_topology_preserves_every_child_kind539 sourced) lift 0).mp
  let relation : Relation 6 := [(1,0),(1,1),(3,2),(3,3),(4,4),(5,5)]
  have checked : checkBisimulation (commonRowGraph539 forcedRichRowsState539 differentRowTopology539) relation = true := by
    decide +revert +kernel
  refine ⟨1,by decide +kernel,1,.nil _,?_⟩
  intro d
  exact bisimulation_observations _ _ ((check_bisimulation_exact ..).mp checked) d 1 0 (by simp [relation])

theorem the_universal_checker_replays_negative_for_one_direction_and_positive_for_mutual_rows539 :
    (∃ (k : Nat) (w : Wire 6 k), replayUniversalRowTable539 sourceWithDifferentRowVertices539 positions537
      differentRowTopology539 differentRowWires539 0 w = some false) ∧
    (∃ (k : Nat) (w : Wire 6 k), replayUniversalRowTable539 forcedRichRowsState539 positions537
      differentRowTopology539 differentRowWires539 0 w = some true) := by
  have real₁ := both_actual_rich_source_variants_realize_the_same_simultaneous_separator_construction539 [(5,13)]
  have real₂ := both_actual_rich_source_variants_realize_the_same_simultaneous_separator_construction539 [(5,13),(13,5)]
  refine ⟨(a_guarded_universal_row_table_replays_both_signs_for_all_source_models539
    the_source_backed_symbolic_topology_retains_three_separate_actual_effect_names539
    (plain_named_row_inclusions_have_no_nontyped_ordinary_atoms539 [(5,13)]) real₁ 0).2.mpr
      one_way_row_fit_has_no_return_valid_in_every_old_model_even_though_one_model_returns539,
    (a_guarded_universal_row_table_replays_both_signs_for_all_source_models539
    adding_the_actual_reverse_constraint_preserves_source_topology_and_really_forces_the_rows539.1
    (plain_named_row_inclusions_have_no_nontyped_ordinary_atoms539 [(5,13),(13,5)]) real₂ 0).1.mpr
      authentic_mutual_rows_give_the_same_nonempty_return_walk_across_all_fits539⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
