import Yulang.GeneralDeclarativeI65I74G21ComputedUniversalRowClasses539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open CommonRoleGraphBisimulation (ObservationallyEqual)

def RowsOfOldModel539 (m : Model) : RowAssignment539 := fun name => (m.assignment name).2

def RealizesUnarySeparator539 (s : State) : Prop :=
  ∃ model, Fits s model ∧ RowsOfOldModel539 model = universalSeparatingRows539 (normalAtoms537 s)

theorem stable_typed_row_step_can_transfer_to_another_model_when_related_rows_remain_equal539
    {table : RowAwareTable539 n} {first last : RowAssignment539} {R : Fin n → Fin n → Prop}
    (agree : ∀ i j a b, (table i).label = .namedRow a → (table j).label = .namedRow b →
      first a = first b → last a = last b)
    {i j : Fin n} (step : RowAwareNext539 table first R i j) :
    RowAwareNext539 table last R i j := by
  cases hi : (table i).label <;> cases hj : (table j).label <;>
    simp only [RowAwareNext539,hi,hj] at step ⊢
  all_goals try exact step
  exact agree i j _ _ hi hj step

theorem graph_using_universal_row_classes_means_exact_interpreted_equality_in_every_old_fit539
    {s : State} {table : RowAwareTable539 n} (checked : RowAwareKinds539 table)
    (i j : Fin n)
    (same : ObservationallyEqual (rowAwareGraph539 table (computedUniversalRowColors539 (normalAtoms537 s) table)) i j)
    (model : Model) (fits : Fits s model) :
    InterpretedVertexSame539 table (RowsOfOldModel539 model) i j := by
  let colors := computedUniversalRowColors539 (normalAtoms537 s) table
  let separator := universalSeparatingRows539 (normalAtoms537 s)
  let rel := ObservationallyEqual (rowAwareGraph539 table colors)
  have exactColors : ExactModelRowColors539 table separator colors :=
    computed_universal_row_classes_are_exact_in_the_separating_assignment539 (normalAtoms537 s) table
  have toActual (u v a b) (left : (table u).label = .namedRow a) (right : (table v).label = .namedRow b)
      (equal : separator a = separator b) : RowsOfOldModel539 model a = RowsOfOldModel539 model b := by
    have labels := (exactColors u v a b left right).mpr equal
    exact rows_identified_by_the_computed_classes_are_equal_in_every_old_fit539 fits left right labels
  have steps (u v : Fin n) (one : rel u v) :
      RowAwareNext539 table (RowsOfOldModel539 model) rel u v :=
    stable_typed_row_step_can_transfer_to_another_model_when_related_rows_remain_equal539 toActual
      (exact_row_color_observations_force_the_same_real_payload_and_ordered_neighbors539 checked exactColors one)
  refine ⟨row_aware_graph_keeps_value_and_effect_kinds_at_every_observation538_539 same,?_,?_⟩
  · intro _
    exact carrier_equality_follows_from_identical_observations538
      (fun depth => a_stable_row_aware_step_preserves_regular_carrier_observations_at_every_depth539 steps depth i j same)
  · intro _
    exact one_interpreted_row_aware_step_preserves_the_actual_row_payload539 (steps i j same)

theorem one_full_model_realizing_the_unary_separator_makes_the_all_fit_interpretation_exact539
    {s : State} {table : RowAwareTable539 n} (kinded : RowAwareKinds539 table)
    (lift : RealizesUnarySeparator539 s) (i j : Fin n) :
    ObservationallyEqual (rowAwareGraph539 table (computedUniversalRowColors539 (normalAtoms537 s) table)) i j ↔
      ∀ (m : Model), Fits s m → InterpretedVertexSame539 table (RowsOfOldModel539 m) i j := by
  constructor
  · exact graph_using_universal_row_classes_means_exact_interpreted_equality_in_every_old_fit539 kinded i j
  · intro all
    obtain ⟨m,fits,exact⟩ := lift
    have agreed := all m fits
    rw [exact] at agreed
    exact (graph_equality_with_exact_model_row_colors_matches_the_actual_interpreted_regular_carrier539 kinded
      (computed_universal_row_classes_are_exact_in_the_separating_assignment539 (normalAtoms537 s) table) i j).mpr agreed

end Yulang.G21OriginalKind535
