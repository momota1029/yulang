import Yulang.GeneralDeclarativeI65I74G21UniversalTypedRowEquality539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open CommonRoleGraphBisimulation (ObservationallyEqual)

def ColorsSoundInEveryOriginalFit542 (s : State) (table : RowAwareTable539 n)
    (colors : Nat → Nat) : Prop :=
  ∀ (i j : Fin n) a b, (table i).label = .namedRow a → (table j).label = .namedRow b →
    colors a = colors b → ∀ m, Fits s m → RowsOfOldModel539 m a = RowsOfOldModel539 m b

/-- It is enough for a common coloring to be sound in each original fit,
and exact under one genuine original fit. The argument is not tied to unary
constraints or to any particular finite enumeration algorithm. -/
theorem any_exact_realized_coloring_characterizes_all_original_fits542
    {s : State} {table : RowAwareTable539 n} {colors : Nat → Nat}
    {seed : Model} (kinded : RowAwareKinds539 table) (fit : Fits s seed)
    (exactColors : ExactModelRowColors539 table (RowsOfOldModel539 seed) colors)
    (sound : ColorsSoundInEveryOriginalFit542 s table colors) (i j : Fin n) :
    ObservationallyEqual (rowAwareGraph539 table colors) i j ↔
      ∀ m, Fits s m → InterpretedVertexSame539 table (RowsOfOldModel539 m) i j := by
  constructor
  · intro same m hm
    let rel := ObservationallyEqual (rowAwareGraph539 table colors)
    have toActual (u v a b) (left : (table u).label = .namedRow a) (right : (table v).label = .namedRow b)
        (rowEq : RowsOfOldModel539 seed a = RowsOfOldModel539 seed b) :
        RowsOfOldModel539 m a = RowsOfOldModel539 m b :=
      sound u v a b left right ((exactColors u v a b left right).mpr rowEq) m hm
    have steps (u v : Fin n) (one : rel u v) :
        RowAwareNext539 table (RowsOfOldModel539 m) rel u v :=
      stable_typed_row_step_can_transfer_to_another_model_when_related_rows_remain_equal539 toActual
        (exact_row_color_observations_force_the_same_real_payload_and_ordered_neighbors539 kinded exactColors one)
    refine ⟨row_aware_graph_keeps_value_and_effect_kinds_at_every_observation538_539 same,?_,?_⟩
    · intro _
      exact carrier_equality_follows_from_identical_observations538
        (fun depth => a_stable_row_aware_step_preserves_regular_carrier_observations_at_every_depth539 steps depth i j same)
    · intro _
      exact one_interpreted_row_aware_step_preserves_the_actual_row_payload539 (steps i j same)
  · intro all
    exact (graph_equality_with_exact_model_row_colors_matches_the_actual_interpreted_regular_carrier539
      kinded exactColors i j).mpr (all seed fit)

end Yulang.G21OriginalKind535
