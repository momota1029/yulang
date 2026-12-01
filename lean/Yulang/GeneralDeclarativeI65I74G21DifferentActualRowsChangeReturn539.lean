import Yulang.GeneralDeclarativeI65I74G21ModelRelativeRowReplay539

set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (Fits)
open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (Relation View observe ObservationallyEqual
  checkBisimulation check_bisimulation_exact bisimulation_observations)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality)

def equalNamedColors539 : Nat → Nat := fun _ => 0

def separateNamedColors539 : Nat → Nat := fun name => if name = 13 then 1 else 0

theorem equal_nonempty_row_colors_actually_reflect_the_full_rows539 :
    ExactModelRowColors539 differentRowTopology539 equalActualRows539 equalNamedColors539 := by
  intro i j a b hi hj
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem the_two_distinct_model_row_colors_prove_distinct_rows_not_just_distinct_names539 :
    ExactModelRowColors539 differentRowTopology539 separatedActualRows539 separateNamedColors539 := by
  intro i j a b _ _
  by_cases a' : a = 13 <;> by_cases b' : b = 13
  · subst a; subst b; simp
  · constructor
    · intro h; simp [separateNamedColors539,a',b'] at h
    · intro h
      have point := congrFun h markerOccurrence539
      simp [separatedActualRows539,a',b'] at point
  · constructor
    · intro h; simp [separateNamedColors539,a',b'] at h
    · intro h
      have point := congrFun h markerOccurrence539
      simp [separatedActualRows539,a',b'] at point
  · have same : separatedActualRows539 a = separatedActualRows539 b := by
      funext k; simp [separatedActualRows539,a',b']
    simp [separateNamedColors539,a',b',same]

theorem equal_active_effects_admit_a_return_to_the_same_regular_observation539 :
    ReturnsUpToEquality (rowAwareGraph539 differentRowTopology539 equalNamedColors539) 0 := by
  let relation : Relation 6 := [(1,0),(1,1),(3,2),(3,3),(4,4),(5,5)]
  have proper : checkBisimulation (rowAwareGraph539 differentRowTopology539 equalNamedColors539) relation = true := by
    decide +kernel +revert
  refine ⟨1,by decide +kernel,1,.nil _,?_⟩
  intro d
  exact bisimulation_observations _ _ ((check_bisimulation_exact ..).mp proper)
    d 1 0 (by simp [relation])

theorem separate_active_row_fiber_distinguishes_the_first_root_from_every_other_vertex539 :
    ∀ j, ObservationallyEqual (rowAwareGraph539 differentRowTopology539 separateNamedColors539) j 0 → j = 0 := by
  have all : ∀ (i : Fin 6), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide +kernel
  intro i eq
  rcases all i with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · have bad := eq 2
    change View.nominal 9 [.scalar 9,.nominal 9 [.cut,.cut,.cut,.cut],.scalar 8,.scalar 1] =
      View.nominal 9 [.scalar 8,.nominal 9 [.cut,.cut,.cut,.cut],.scalar 8,.scalar 1] at bad
    cases bad
  all_goals
    have bad := eq 1
    cases bad

theorem when_the_actual_active_effect_rows_separate_the_original_root_has_no_quotient_return539 :
    ¬ ReturnsUpToEquality (rowAwareGraph539 differentRowTopology539 separateNamedColors539) 0 := by
  intro positive
  obtain ⟨child,edge,last,walk,eq⟩ := positive
  have noEdge : ∀ (x : Fin 6), (0 : Fin 6) ∉ successors (rowAwareGraph539 differentRowTopology539 separateNamedColors539) x := by
    decide +kernel
  have different : child ≠ 0 := fun h => noEdge 0 (h ▸ edge)
  exact absent_incoming_vertex_cannot_be_reached_from_a_distinct_vertex538 noEdge different walk
    (separate_active_row_fiber_distinguishes_the_first_root_from_every_other_vertex539 last eq)

theorem same_actual_typed_topology_has_opposite_verified_return_signs_in_two_fitting_models539 :
    (∃ (k : Nat) (w : Wire 6 k),
      replayRowAwareTable539 sourceWithDifferentRowVertices539 positions537 differentRowTopology539
        differentRowWires539 equalNamedColors539 0 w = some true) ∧
    (∃ (k : Nat) (w : Wire 6 k),
      replayRowAwareTable539 sourceWithDifferentRowVertices539 positions537 differentRowTopology539
        differentRowWires539 separateNamedColors539 0 w = some false) := by
  let source := the_source_backed_symbolic_topology_retains_three_separate_actual_effect_names539
  have kinds := authentic_row_aware_topology_preserves_every_child_kind539 source
  have pos := when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539 kinds
    equal_nonempty_row_colors_actually_reflect_the_full_rows539 0
  have neg := when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539 kinds
    the_two_distinct_model_row_colors_prove_distinct_rows_not_just_distinct_names539 0
  exact ⟨(row_aware_source_replay_resolves_both_signs_under_independently_exact_colors539 source
      equal_nonempty_row_colors_actually_reflect_the_full_rows539 0).1.mpr
        (pos.mp equal_active_effects_admit_a_return_to_the_same_regular_observation539),
    (row_aware_source_replay_resolves_both_signs_under_independently_exact_colors539 source
      the_two_distinct_model_row_colors_prove_distinct_rows_not_just_distinct_names539 0).2.mpr
       (fun h => when_the_actual_active_effect_rows_separate_the_original_root_has_no_quotient_return539 (neg.mpr h))⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
