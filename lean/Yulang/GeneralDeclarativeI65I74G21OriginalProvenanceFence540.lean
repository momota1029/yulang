import Yulang.GeneralDeclarativeI65I74G21ReplayOriginalOnlyAuthored540
import Yulang.GeneralDeclarativeI65I74G21AuthoredRecoveredFixture540

set_option maxHeartbeats 20000000
set_option maxRecDepth 26000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (State)
open Yulang.QuotientObservation471 (Wire)

theorem the_same_actual_shared_slot_returns_with_only_the_original_source_reader540 :
    ∃ (k : Nat) (w : Wire 6 k),
      replayOriginalOnlyAuthoredRows540 sourceWithAnAuthoredRowCorrelation539 positions537
        differentRowTopology539 differentRowWires539 0 w = some true := by
  have accepted : EntireUnaryAtoms539 (normalAtoms537 sourceWithAnAuthoredRowCorrelation539) :=
    (unary_guard_accepts_exactly_complete_input_shape539 _).mp (by decide +kernel)
  exact (the_original_provenance_check_alone_suffices_for_both_authored_replay_signs540
    actual_shared_authored_slots_compile_their_exact_original_rows540 accepted
    ⟨oldModelWithOneSharedVisibleRow539,the_correlated_visible_frame_has_a_real_old_fit_with_nonempty_rows539.1⟩
    both_actual_typed_graph_reads_survive_compiling_the_authored_correlation540.1 0).1.mpr
    preserving_the_shared_authored_row_correlation_recovers_the_true_all_fit_return539

def sourceWithAuthoredEmptyEquality540 : State :=
  {sourceWithAnAuthoredRowCorrelation539 with current := {sourceWithAnAuthoredRowCorrelation539.current with
    visible := [firstRowView539, {firstRowView539 with arguments := [.row .empty]}]}}

def authoredEmptyPairs540 : AuthoredRowPairs540 :=
  [(.named 5,.named 5),(.named 5,.empty),(.empty,.named 5),(.empty,.empty)]

theorem the_actual_authored_empty_view_compiles_the_named_row_to_empty540 :
    compileAuthoredVisible540 sourceWithAuthoredEmptyEquality540.current.visible =
      some authoredEmptyPairs540 := by
  decide +kernel

/-- An appended semantic row constraint is not an original authored
ordinal. This is a real old named operand and an actual ground checker. -/
theorem a_compiled_row_edge_can_pass_the_ground_reader_at_a_non_original_ordinal540 :
    (readOriginalNamedRow539 sourceWithAuthoredEmptyEquality540 positions537 originalEffect539).map
      (fun op => checkGroundLeaf537 sourceWithAuthoredEmptyEquality540 op (.rowUpperEmpty 5 3)) = some false ∧
    (readOriginalNamedRow539 sourceWithAuthoredEmptyEquality540 positions537 originalEffect539).map
      (fun op => checkGroundLeaf537 (appendAuthoredRowsToOrdinary540 sourceWithAuthoredEmptyEquality540
        authoredEmptyPairs540) op (.rowUpperEmpty 5 3)) = some true := by
  decide +kernel

end Yulang.G21OriginalKind535.Actual.Cyclic537
