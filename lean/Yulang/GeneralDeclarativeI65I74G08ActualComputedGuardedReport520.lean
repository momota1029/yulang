import Yulang.GeneralDeclarativeI65I74G08ProduceReadyOuterRival520
import Yulang.GeneralDeclarativeI65I74G08ActualPendingRoster520
import Yulang.GeneralDeclarativeI65I74G08ExactReadyMixedReport520
import Yulang.GeneralDeclarativeI65I74GuardedSupplyWitness507

set_option maxHeartbeats 65000000
set_option maxRecDepth 55000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open CandidateTape485
open ResidualScope508 (readOriginalEventTable509)
open SourceSupport502 (readCandidateReceipt502 fixed_guarded_source_supply_holds_on_independent_original_stages507)

def guardedOriginalRequests520 :
    ExplicitOriginalRivalRequests520 outerMixedProblem520 (PlainSourceRows518 outerMixedLedger520) :=
  fun _ ord d _ =>
    if ord = 1 then
      (readPlainCandidateAtOriginalSlot518 (p:=outerMixedProblem520) _ ord d outerMixedFrame520
        outer_mixed_plain_ready_at_its_actual_raw_slot520 mixedPlainReports519).map
          (fun actual => .inl (.matched (.wholePlain actual)))
    else if ord = 2 then some (.inr ()) else none

def autoMixedInputs520 := produceRequestedOuterRivalInputs520 outerMixedLedger520 guardedOriginalRequests520

theorem the_mixed_rivals_literal_negative_key_is_produced_from_source_without_a_hand_written_key520 :
    (synthesizeReadyOuterRival520 outerMixedLedger520 1 2 outerRivalDecl520).map
      (fun actual => ([actual.key.index,actual.key.ordinal,actual.key.originalSite,
        actual.outer.sourceOrdinal,actual.outer.expected,actual.outer.found] : List Nat)) =
      some [1,2,11,1,wrongOuterTag520,fixtureTag517] ∧
    (synthesizeReadyOuterRival520 outerMixedLedger520 1 2 outerRivalDecl520).map
      (fun actual => actual.key.originalArgument) = some (10,11,12) ∧
    (synthesizeReadyOuterRival520 outerMixedLedger520 0 1 literalPlainDecl518).isSome = false ∧
    (synthesizeReadyOuterRival520 (outerEpochLedger520 false) 1 2 outerRivalDecl520).isSome = false := by
  decide +kernel

def checkTheActualComputedMixedReport520 := actualOuterMixedReceipt520.map fun (coords,receipt) =>
  checkReadyGuardedPlainReport520 outerMixedLedger520 autoMixedInputs520
    (readOriginalEventTable509 outerActualChildren520) outerMixedChecked520 openLowerDefinedPositions519
    openLowerDefinedRel519 coords outerPermission520 receipt literalOuterMixedReport520 literalWhereCode518

theorem the_original_rival_producer_and_signed_tape_compiler_reach_the_same_real_where_and_b6_report520 :
    checkTheActualComputedMixedReport520 = some true := by decide +kernel

theorem there_is_an_independent_ready_source_judgment_for_the_real_computed_nonpoint_mixed_report520 :
    Nonempty (LiteralReadyMixedReport520 outerMixedLedger520 autoMixedInputs520
      (readOriginalEventTable509 outerActualChildren520) outerMixedChecked520 openLowerDefinedPositions519
      openLowerDefinedRel519 [0] (fun _ _ => False) literalOuterMixedReport520) := by
  obtain ⟨result,receiptWas,checked⟩ := Option.map_eq_some_iff.mp
    the_original_rival_producer_and_signed_tape_compiler_reach_the_same_real_where_and_b6_report520
  obtain ⟨coords,receipt⟩ := result
  have same : coords = [0] := by
    have res : (actualOuterMixedReceipt520.map fun r => r.1) = some coords := by simp [receiptWas]
    have actual : (actualOuterMixedReceipt520.map fun r => r.1) = some [0] := by decide +kernel
    exact Option.some.inj (res.symm.trans actual)
  subst coords
  exact any_accepted_ready_mixed_report_has_its_independent_original_witness520 outerMixedLedger520
    autoMixedInputs520 _ outerMixedChecked520 openLowerDefinedPositions519 openLowerDefinedRel519 [0]
    outerPermission520 receipt (fun _ _ => False) (fun _ _ => by simp [outerPermission520]) literalOuterMixedReport520
    literalWhereCode518 checked

theorem the_fixed_source_supply_can_replay_the_computed_rival_at_its_same_real_two_indices520 :
    ∃ rows w, readCandidateReceipt502 rows 1 2 outerRivalDecl520 w = some .rigidMismatch := by
  let r := (synthesizeReadyOuterRival520 outerMixedLedger520 1 2 outerRivalDecl520).get
    (by decide +kernel)
  obtain ⟨rows,w,ra,_⟩ :=
    the_frozen_source_supply_replays_the_same_guarded_negative_but_not_the_new_positive_lane520
      fixed_guarded_source_supply_holds_on_independent_original_stages507 r exactGuardedRivalCell520
  exact ⟨rows,w,ra⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
