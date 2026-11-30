import Yulang.GeneralDeclarativeI65I74G21InterpretedRowDemandStep539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (Row observeTy Equivalent)
open CommonRoleGraphBisimulation (observe ObservationallyEqual)

theorem one_interpreted_row_aware_step_preserves_the_actual_row_payload539
    {table : RowAwareTable539 n} {rows : RowAssignment539} {R : Fin n → Fin n → Prop} {i j : Fin n}
    (same : RowAwareNext539 table rows R i j) :
    interpretedRow539 table rows i = interpretedRow539 table rows j := by
  cases hi : (table i).label <;> cases hj : (table j).label <;>
    simp only [RowAwareNext539,hi,hj] at same
  all_goals try exact False.elim same
  all_goals simp [interpretedRow539,RowAwareLabel539.rowOf,hi,hj]
  exact same

theorem a_stable_row_aware_step_preserves_regular_carrier_observations_at_every_depth539
    {table : RowAwareTable539 n} {rows : RowAssignment539} {R : Fin n → Fin n → Prop}
    (step : ∀ i j, R i j → RowAwareNext539 table rows R i j) :
    ∀ d i j, R i j → observeTy d (interpretedValue539 table rows i) =
      observeTy d (interpretedValue539 table rows j) := by
  have layer (d : Nat)
      (children : ∀ (a b : Kind × Fin n), a.1 = b.1 → R a.2 b.2 →
        interpretedViewEdge539 table rows d a = interpretedViewEdge539 table rows d b) :
      ∀ i j, R i j → observeTy d (interpretedValue539 table rows i) =
        observeTy d (interpretedValue539 table rows j) := by
    intro i j r
    have same := step i j r
    cases hi : (table i).label <;> cases hj : (table j).label <;>
      simp only [RowAwareNext539,hi,hj] at same
    all_goals try exact False.elim same
    case base.base a b =>
      have one := (interpreted_base_and_row_placeholders_have_distinct_value_layers539 table rows i).1 _ hi
      have two := (interpreted_base_and_row_placeholders_have_distinct_value_layers539 table rows j).1 _ hj
      rw [one,two,same]
    case namedRow.namedRow a b =>
      rw [(interpreted_base_and_row_placeholders_have_distinct_value_layers539 table rows i).2 _ hi,
        (interpreted_base_and_row_placeholders_have_distinct_value_layers539 table rows j).2 _ hj]
    case nominal.nominal k as l bs =>
      obtain ⟨tag,edge⟩ := same
      rw [interpreted_nominal_preserves_the_real_row_payload_at_every_depth539 hi,
          interpreted_nominal_preserves_the_real_row_payload_at_every_depth539 hj,tag]
      rw [paired_sorted_edges_have_entire_ordered_mapped_lists538 children edge]
  intro d
  induction d with
  | zero =>
    apply layer 0
    rintro ⟨ak,i⟩ ⟨bk,j⟩ k pair
    change ak = bk at k
    subst bk
    cases ak
    · rfl
    · exact congrArg Sum.inr (one_interpreted_row_aware_step_preserves_the_actual_row_payload539 (step i j pair))
  | succ d ih =>
    apply layer (d+1)
    rintro ⟨ak,i⟩ ⟨bk,j⟩ k pair
    change ak = bk at k
    subst bk
    cases ak
    · change Sum.inl (observeTy d (interpretedValue539 table rows i)) =
        Sum.inl (observeTy d (interpretedValue539 table rows j))
      exact congrArg Sum.inl (ih i j pair)
    · exact congrArg Sum.inr (one_interpreted_row_aware_step_preserves_the_actual_row_payload539 (step i j pair))

theorem graph_equality_with_exact_model_row_colors_matches_the_actual_interpreted_regular_carrier539
    {table : RowAwareTable539 n} {rows : RowAssignment539} {colors : Nat → Nat}
    (kinded : RowAwareKinds539 table) (valid : ExactModelRowColors539 table rows colors) (i j : Fin n) :
    ObservationallyEqual (rowAwareGraph539 table colors) i j ↔ InterpretedVertexSame539 table rows i j := by
  constructor
  · intro eq
    let r := ObservationallyEqual (rowAwareGraph539 table colors)
    have step (u v : Fin n) (one : r u v) : RowAwareNext539 table rows r u v :=
      exact_row_color_observations_force_the_same_real_payload_and_ordered_neighbors539 kinded valid one
    have all := fun d => a_stable_row_aware_step_preserves_regular_carrier_observations_at_every_depth539 step d i j eq
    exact ⟨row_aware_graph_keeps_value_and_effect_kinds_at_every_observation538_539 eq,
      fun _ => carrier_equality_follows_from_identical_observations538 all,
      fun _ => one_interpreted_row_aware_step_preserves_the_actual_row_payload539 (step i j eq)⟩
  · intro eq
    exact a_stable_typed_row_relation_preserves_every_finite_graph_observation539 valid
       (model_interpreted_vertex_equivalence_is_closed_under_the_exact_typed_step539 kinded) i j eq

end Yulang.G21OriginalKind535
