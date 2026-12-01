import Yulang.GeneralDeclarativeI65I74G10MixedFrameEmitter524
import Yulang.GeneralDeclarativeI65I74G10ActualMixedInputs524

set_option maxHeartbeats 62000000
set_option maxRecDepth 56000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open WholeMerge517 WholeMerge517.Fixture
open CandidateTape485
open ResidualScope508

def authoredMixedChild524 : PhysicalOriginalFrame509 frozenMixedProblem521 :=
  let selected := frozenMixedSelectedChild521
  ⟨literalPlainChild518,⟨frozenMixedChildFrame521,selected.tape,selected.picked,selected.origin,
    selected.ordinal,selected.node.checked,fun _ _ => rfl⟩⟩

def emitActualMixed524 (known : Bool) (gate : Option PreElection485)
    (frames : List (PhysicalOriginalFrame509 frozenMixedProblem521)) : Option Checker408.Result :=
  emitElectedMixedFromFrames524 (realMixedHeadReader524 known) gate frames

theorem the_original_mixed_frames_emit_both_actual_ordinal_outputs_without_report_or_numeric_packets524 :
    (emitActualMixed524 true (some (.allSafe [1])) [authoredMixedChild524]).map (fun r =>
      GeneralDeclarativeWitnessTree349.eqTree r.tree frozenMixedExpectedReport521.tree &&
      GeneralDeclarativeWitnessTree349.eqResult r.verdict frozenMixedExpectedReport521.verdict &&
      WhereAssociated432.compareWrites432 r.writes frozenMixedExpectedReport521.writes) = some true := by
  decide +kernel

theorem mixed_body_cannot_be_materialized_from_a_missing_slot_wrong_gate_or_absent_literal_where_child524 :
    (emitActualMixed524 false (some (.allSafe [1])) [authoredMixedChild524]).isSome = false ∧
    (emitActualMixed524 true (some (.allSafe [0])) [authoredMixedChild524]).isSome = false ∧
    (emitActualMixed524 true (some (.recursive [1])) [authoredMixedChild524]).isSome = false ∧
    (emitActualMixed524 true (some (.allSafe [1])) []).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
