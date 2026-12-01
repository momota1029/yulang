import Yulang.GeneralDeclarativeI65I74G21ReplayCompiledAuthoredRows540

set_option maxHeartbeats 20000000
set_option maxRecDepth 26000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (State)
open Yulang.QuotientObservation471 (Wire)

def actualTwoViewConstraints540 : AuthoredRowPairs540 :=
  [(.named 5,.named 5),(.named 5,.named 13),(.named 13,.named 5),(.named 13,.named 13)]

theorem actual_shared_authored_slots_compile_their_exact_original_rows540 :
    compileAuthoredVisible540 sourceWithAnAuthoredRowCorrelation539.current.visible =
      some actualTwoViewConstraints540 := by
  decide +kernel

theorem both_actual_typed_graph_reads_survive_compiling_the_authored_correlation540 :
    checkRowAwareTable539 sourceWithAnAuthoredRowCorrelation539 positions537
      differentRowTopology539 differentRowWires539 = true ∧
    checkRowAwareTable539 (appendAuthoredRowsToOrdinary540 sourceWithAnAuthoredRowCorrelation539
      actualTwoViewConstraints540) positions537 differentRowTopology539 differentRowWires539 = true := by
  decide +kernel

theorem authored_row_replay_now_produces_the_actual_uniform_positive_the_factor_guard_refused540 :
    (∀ (k : Nat) (w : Wire 6 k), replayFactoredSourceRows539 sourceWithAnAuthoredRowCorrelation539
      positions537 differentRowTopology539 differentRowWires539 0 w = none) ∧
    ∃ (k : Nat) (w : Wire 6 k), replayCompiledAuthoredRows540 sourceWithAnAuthoredRowCorrelation539
      positions537 differentRowTopology539 differentRowWires539 0 w = some true := by
  have accepted : EntireUnaryAtoms539 (normalAtoms537 sourceWithAnAuthoredRowCorrelation539) :=
    (unary_guard_accepts_exactly_complete_input_shape539 _).mp (by decide +kernel)
  refine ⟨replay_refuses_the_correlated_authored_frame_even_when_the_typed_topology_reads539.2,?_⟩
  exact (actual_authored_source_replays_the_two_exact_uniform_return_signs_in_the_compiled_fragment540
    actual_shared_authored_slots_compile_their_exact_original_rows540 accepted
    ⟨oldModelWithOneSharedVisibleRow539,the_correlated_visible_frame_has_a_real_old_fit_with_nonempty_rows539.1⟩
    both_actual_typed_graph_reads_survive_compiling_the_authored_correlation540.1
    both_actual_typed_graph_reads_survive_compiling_the_authored_correlation540.2 0).1.mpr
    preserving_the_shared_authored_row_correlation_recovers_the_true_all_fit_return539

def sourceWithJoinedAuthoredView540 : State :=
  {sourceWithAnAuthoredRowCorrelation539 with current := {sourceWithAnAuthoredRowCorrelation539.current with
    visible := [{firstRowView539 with arguments := [.row (.join (.var 5) (.var 13))]}]}}

theorem a_real_unhandled_joined_authored_operand_is_unsupported_not_a_negative_replay540 :
    ∀ (k : Nat) (w : Wire 6 k), replayCompiledAuthoredRows540 sourceWithJoinedAuthoredView540
      positions537 differentRowTopology539 differentRowWires539 0 w = none := by
  intro k w
  exact unsupported_authored_syntax_or_an_unreadable_original_source_gives_no_sign540
    sourceWithJoinedAuthoredView540 positions537 differentRowTopology539 differentRowWires539 0
    (Or.inl (by decide +kernel)) w

end Yulang.G21OriginalKind535.Actual.Cyclic537
