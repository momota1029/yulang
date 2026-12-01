import Yulang.GeneralDeclarativeI65I74G08GuardedLowerReadiness520
import Yulang.GeneralDeclarativeI65I74G08ActualGuardedBody520

set_option maxHeartbeats 49000000
set_option maxRecDepth 51000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open SourceSupport502 (SourceLedger502 readGuardedSourceClash507)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open GeneralDeclarativeHead320 (Equation)
open CandidateTape485

def exactLowerRow520 : Equation := PlainMerged416.variantRow416 10 fixtureTag517 30

def outerEpochTable520 (release : Bool) : Table :=
  ⟨signedOpenRows519.drop 1,[(exactLowerRow520,711)],if release then [711] else []⟩

def outerEpochAttached520 (release : Bool) :
    Attached outerMixedCore520.current.ordinary (outerEpochTable520 release) :=
  (attach _ _).get (by cases release <;> decide +kernel)

def outerEpochLedger520 (release : Bool) : SourceLedger502 outerMixedProblem520 where
  done := (· ∈ (outerEpochTable520 release).released)
  backed := support (outerEpochAttached520 release)
  table := outerEpochTable520 release
  frames := []
  tableAttached := ⟨outerEpochAttached520 release⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff (outerEpochAttached520 release) e).symm

theorem exactGuardedRivalCell520 : OriginalRosterCell485 outerMixedProblem520 1 (2,outerRivalDecl520) :=
  (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)

def outsiderRivalWire520 : OriginalAssessmentInput520 outerMixedProblem520 [] :=
  fun i ord _ _ => if i = 1 ∧ ord = 2 then some (.inr exactOuterWire520) else none

def exactRivalAtEpoch520 (release : Bool) :=
  readGuardedAssessment520 (outerEpochLedger520 release)
    (requireOriginalLowersBeforeNewRivals520 (outerEpochLedger520 release) outsiderRivalWire520)
    1 2 outerRivalDecl520 exactGuardedRivalCell520

theorem independent_center_clash_does_not_pretend_to_know_the_old_lower_after_masking_its_origin520 :
    readGuardedSourceClash507 (outerEpochLedger520 false) exactOuterKey520 [] = true ∧
    (readGuardedOuterRival520 (outerEpochLedger520 false) 1 2 outerRivalDecl520 exactOuterWire520).isSome = true ∧
    allOriginalLowersReady520 (outerEpochLedger520 false) = false ∧
    (exactRivalAtEpoch520 false).isSome = false := by
  decide +kernel

theorem resolving_the_actual_lower_owner_restores_the_same_center_packet_without_rewriting_raw_rows520 :
    allOriginalLowersReady520 (outerEpochLedger520 true) = true ∧
    (exactRivalAtEpoch520 true).isSome = true ∧
    (actualOuterMixedReceipt520.bind fun (coords,receipt) =>
      readOpenSignedRoster519 outerMixedProblem520 outerMixedChecked520 openLowerDefinedPositions519
        openLowerDefinedRel519 coords outerPermission520 receipt) = some [(1,false),(2,false)] := by
  decide +kernel

theorem ready_guarded_mixed_report_still_passes_the_actual_signed_before_and_after_source_boundary520 :
    (actualOuterMixedReceipt520.map fun (coords,receipt) =>
      checkReadyGuardedPlainReport520 outerMixedLedger520 (outerMixedCandidatePacket520 (some exactOuterWire520))
        (ResidualScope508.readOriginalEventTable509 outerActualChildren520)
        outerMixedChecked520 openLowerDefinedPositions519 openLowerDefinedRel519 coords outerPermission520 receipt
        literalOuterMixedReport520 literalWhereCode518) = some true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
