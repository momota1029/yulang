import Yulang.GeneralDeclarativeI65I74G10OriginalHeadCatalogue524
import Yulang.GeneralDeclarativeI65I74G10ActualFrameEmission524
import Yulang.GeneralDeclarativeI65I74G10PendingFixture524

set_option maxHeartbeats 69000000
set_option maxRecDepth 60000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open WholeMerge517 WholeMerge517.Fixture
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485

def onlyActualMultiPlainFrame524 : PlainFrameInput524 multiSourceProblem524 :=
  ⟨multiGuardedFrame524,multi_guarded_winner_is_ready_at_new_actual_ordinal524⟩

def independentAutomaticMultiReader524 (frames : List (PlainFrameInput524 multiSourceProblem524)) :
    G09OriginalReader522 multiSourceLedger524 :=
  automaticPlainOrGuarded524 multiSourceLedger524 frames (fun _ _ _ _ => none)

def automaticMultiSourceReport524 (frames : List (PlainFrameInput524 multiSourceProblem524)) :
    Option Checker408.Result := do
  let (coords,receipt) ← produceOpenSignedReceipt519 multiSourceProblem524 multiGuardedChecked524
    openLowerDefinedPositions519 openLowerDefinedRel519 outerPermission520
  emitG10FromOriginalFrames524 (independentAutomaticMultiReader524 frames)
    [originalMultiChildFrame524] multiGuardedChecked524 openLowerDefinedPositions519
    openLowerDefinedRel519 coords outerPermission520 receipt

theorem actual_source_frames_generate_all_three_marks_without_any_supplied_local_assessments524 :
    checkOriginalMarks524 (independentAutomaticMultiReader524 [onlyActualMultiPlainFrame524])
      multiGuardedMarks524 = true ∧
    (readOriginalMarks524 (independentAutomaticMultiReader524 []) 0 (visible485 multiSourceProblem524)).isSome =
      false := by
  decide +kernel

theorem original_parent_and_child_frames_alone_supply_every_plain_packet_and_the_actual_selected_report524 :
    (automaticMultiSourceReport524 [onlyActualMultiPlainFrame524]).map (fun r =>
      GeneralDeclarativeWitnessTree349.eqTree r.tree multiSourceReport524.tree &&
      GeneralDeclarativeWitnessTree349.eqResult r.verdict multiSourceReport524.verdict &&
      WhereAssociated432.compareWrites432 r.writes multiSourceReport524.writes) = some true ∧
    (automaticMultiSourceReport524 []).isSome = false := by
  decide +kernel

def actualWaitingAugmentedReader524 : G09OriginalReader522 waitingSourceLedger520 :=
  automaticPlainOrGuarded524 waitingSourceLedger520 [] (pendingG10Reader524 .observed)

theorem a_real_supplied_pending_observation_survives_automatic_decoding_at_the_same_slot524 :
    checkOriginalMarks524 actualWaitingAugmentedReader524 genuinePendingMarks524 = true ∧
    electOriginalSeat524 actualWaitingAugmentedReader524 (some (.allSafe [0,1])) = none := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
