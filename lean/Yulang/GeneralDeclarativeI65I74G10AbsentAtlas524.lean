import Yulang.GeneralDeclarativeI65I74G10FullAutomaticFixture524
import Yulang.GeneralDeclarativeI65I74G10PreflightFirst524

set_option maxHeartbeats 62000000
set_option maxRecDepth 54000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open WholeMerge517 WholeMerge517.Fixture
open CandidateTape485
open MergedAmbiguity522 (G09OriginalReader522)

def samePlainButAbsentB6Frame524 : PlainFrameInput524 multiGuardedProblem524 :=
  ⟨multiGuardedFrame524,multi_guarded_winner_is_ready_at_new_actual_ordinal524⟩

def absentAtlasReader524 : G09OriginalReader522 multiGuardedLedger524 :=
  automaticPlainOrGuarded524 multiGuardedLedger524 [samePlainButAbsentB6Frame524] (fun _ _ _ _ => none)

def noAtlasOriginalElection524 : Option (Option Seat524) := do
  let (coords,receipt) ← multiGuardedReceipt524
  pure (signedG10PreflightFirst524 absentAtlasReader524 multiGuardedChecked524 openLowerDefinedPositions519
    openLowerDefinedRel519 coords outerPermission520 receipt)

def noAtlasBody524 : Option Bool := do
  let (coords,receipt) ← multiGuardedReceipt524
  pure (readSignedG10PlainBody524 absentAtlasReader524 multiGuardedChecked524 openLowerDefinedPositions519
    openLowerDefinedRel519 coords outerPermission520 receipt).isSome

theorem an_actual_unavailable_B6_atlas_cannot_demote_a_verified_preoutput_g10_head_match524 :
    (checkOriginalMarks524 absentAtlasReader524 multiGuardedMarks524 = true) ∧
    noAtlasOriginalElection524 = some (some ⟨1,2,81⟩) ∧
    noAtlasBody524 = some false ∧
    (automaticMultiSourceReport524 [onlyActualMultiPlainFrame524]).isSome = true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
