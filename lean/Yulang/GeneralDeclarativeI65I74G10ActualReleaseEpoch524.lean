import Yulang.GeneralDeclarativeI65I74G10FullAutomaticFixture524
import Yulang.GeneralDeclarativeI65I74G08ActualMaskedGuard520

set_option maxHeartbeats 64000000
set_option maxRecDepth 55000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open WholeMerge517 WholeMerge517.Fixture
open CandidateTape485
open SourceSupport502 (SourceLedger502 readGuardedSourceClash507)
open MergedAmbiguity522 (G09OriginalReader522)
open GeneralDeclarativeWitnessOrigins350 (support visible_iff)

def actualReleaseLedger524 (released : Bool) : SourceLedger502 multiSourceProblem524 where
  done := (· ∈ (outerEpochTable520 released).released)
  backed := support (outerEpochAttached520 released)
  table := outerEpochTable520 released
  frames := []
  tableAttached := ⟨outerEpochAttached520 released⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff (outerEpochAttached520 released) e).symm

def releaseEpochReader524 (released : Bool) : G09OriginalReader522 (actualReleaseLedger524 released) :=
  automaticPlainOrGuarded524 (actualReleaseLedger524 released) [onlyActualMultiPlainFrame524] (fun _ _ _ _ => none)

def releaseEpochMarks524 (released : Bool) :=
  readOriginalMarks524 (releaseEpochReader524 released) 0 (visible485 multiSourceProblem524)

def releaseEpochElection524 (released : Bool) : Option (Option Seat524) := do
  let (coords,gate) ← produceOpenSignedReceipt519 multiSourceProblem524 multiGuardedChecked524
    openLowerDefinedPositions519 openLowerDefinedRel519 outerPermission520
  pure (signedOriginalSeat524 (releaseEpochReader524 released) multiGuardedChecked524
    openLowerDefinedPositions519 openLowerDefinedRel519 coords outerPermission520 gate)

def releaseEpochReport524 (released : Bool) : Option Checker408.Result := do
  let (coords,gate) ← produceOpenSignedReceipt519 multiSourceProblem524 multiGuardedChecked524
    openLowerDefinedPositions519 openLowerDefinedRel519 outerPermission520
  emitG10FromOriginalFrames524 (releaseEpochReader524 released)
    [originalMultiChildFrame524] multiGuardedChecked524 openLowerDefinedPositions519
    openLowerDefinedRel519 coords outerPermission520 gate

def movedActualClashKey524 : G06Scope498.G06ConflictKey498 :=
  {exactOuterKey520 with index := 0, ordinal := 1}

theorem an_actual_center_clash_is_already_present_but_cannot_authorize_victory_until_the_real_lower_is_released524 :
    readGuardedSourceClash507 (actualReleaseLedger524 false) movedActualClashKey524 [] = true ∧
    allOriginalLowersReady520 (actualReleaseLedger524 false) = false ∧
    allOriginalLowersReady520 (actualReleaseLedger524 true) = true ∧
    (releaseEpochMarks524 false).isSome = false ∧
    releaseEpochMarks524 true = some multiGuardedMarks524 ∧
    releaseEpochElection524 false = some none ∧
    releaseEpochElection524 true = some (some ⟨1,2,81⟩) := by
  decide +kernel

theorem unchanged_raw_signed_coverage_is_not_enough_before_actual_release_and_the_after_report_is_exact524 :
    multiGuardedBits524 = some [(1,false),(2,false),(3,false)] ∧
    (releaseEpochReport524 false).isSome = false ∧
    (releaseEpochReport524 true).map (fun r =>
      GeneralDeclarativeWitnessTree349.eqTree r.tree multiSourceReport524.tree &&
      GeneralDeclarativeWitnessTree349.eqResult r.verdict multiSourceReport524.verdict &&
      WhereAssociated432.compareWrites432 r.writes multiSourceReport524.writes) = some true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
