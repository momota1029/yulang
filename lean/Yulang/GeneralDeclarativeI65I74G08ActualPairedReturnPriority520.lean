import Yulang.GeneralDeclarativeI65I74G08ActualPairedMixedReport520
import Yulang.GeneralDeclarativeI65I74G08OpenReturningChildFixture519

set_option maxHeartbeats 55000000
set_option maxRecDepth 54000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

def nestedReturningRows520 : List Equation :=
  wholeFixtureRows517 ++ [⟨30,.variant childReturnTag519 (.variable 30)⟩,nestedObservedPayload520]

def nestedReturningCore520 : GeneralDeclarativeI65.State :=
  {nestedBoundaryCore520 with current := {nestedBoundaryCore520.current with
    ordinary := ⟨⟨[],[]⟩,nestedReturningRows520⟩}}

def nestedReturningProblem520 : FullProblem :=
  liftProblem ⟨⟨nestedReturningCore520,⟨fun _ _ _ _ => none⟩⟩,literalPlainRequest518⟩

def nestedReturningTable520 : Table := ⟨nestedReturningRows520,[],[]⟩
def nestedReturningAttached520 : Attached nestedReturningCore520.current.ordinary nestedReturningTable520 :=
  (attach _ _).get (by decide +kernel)

def nestedReturningLedger520 : SourceLedger502 nestedReturningProblem520 where
  done := (· ∈ nestedReturningTable520.released)
  backed := support nestedReturningAttached520
  table := nestedReturningTable520
  frames := []
  tableAttached := ⟨nestedReturningAttached520⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff nestedReturningAttached520 e).symm

def nestedReturningChecked520 : CheckedTable nestedReturningCore520.current :=
  ⟨[literalPlainDecl518,nestedRivalDecl520],fun d member => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact nested_mixed_plain_is_ready_in_the_actual_registry520
    · exact nested_actual_rival_is_ready_in_the_actual_registry520⟩

def nestedReturningGeometry520 : Positions 4 :=
  {openLowerDefinedPositions519 with signs := [.variant fixtureTag517,.variant childReturnTag519]}

def nestedReturningSignedReceipt520 := produceOpenSignedReceipt519 nestedReturningProblem520
  nestedReturningChecked520 nestedReturningGeometry520 openLowerDefinedRel519 pairedInnerWirePermit520

theorem returned_nested_candidate_has_its_same_actual_visible_and_raw_seats520 :
    OriginalRosterCell485 nestedReturningProblem520 1 (2,nestedRivalDecl520) :=
  (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)

/-- Unlike the constructor clash test, the signed visitor follows the
physical lower input. It can see a real return even though the same
candidate has a separate positive mismatch at the backed center. -/
theorem a_true_authorized_candidate_return_is_not_erased_by_a_real_typed_paired_clash520 :
    OpenTail414.checkRawDemandCycle496 nestedReturningCore520.current.ordinary literalPlainRequest518.demand = false ∧
    (readReadyPairedNegative520 nestedReturningLedger520 returned_nested_candidate_has_its_same_actual_visible_and_raw_seats520
      genuineNestedClashKey520 []).isSome = true ∧
    (nestedReturningSignedReceipt520.bind fun (coords,receipt) =>
      readOpenSignedRoster519 nestedReturningProblem520 nestedReturningChecked520 nestedReturningGeometry520
        openLowerDefinedRel519 coords pairedInnerWirePermit520 receipt) = some [(1,false),(2,true)] ∧
    (nestedReturningSignedReceipt520.bind fun (coords,receipt) =>
      gateOpenRoster519 nestedReturningProblem520 nestedReturningChecked520 nestedReturningGeometry520
        openLowerDefinedRel519 coords pairedInnerWirePermit520 receipt) = some (.recursive [2]) := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
