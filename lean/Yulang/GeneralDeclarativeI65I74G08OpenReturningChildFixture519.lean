import Yulang.GeneralDeclarativeI65I74G08OpenReceiptRoundtrip519
import Yulang.GeneralDeclarativeI65I74G08OpenFootprintFixture519

set_option maxHeartbeats 45000000
set_option maxRecDepth 53000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open RetainedFull445 (FullProblem liftProblem)
open CandidateTape485
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

def childReturnTag519 : Nat := 787

/-- The lower root points to a *different* structural label whose only
child returns to itself. Root safety and a candidate's signed child check
are therefore visibly distinct in the very same receipt. -/
def openReturningChildCore519 : GeneralDeclarativeI65.State :=
  {openStructuralCore519 with current :=
    {openStructuralCore519.current with ordinary :=
      {openStructuralCore519.current.ordinary with equations :=
        wholeFixtureRows517 ++ [⟨30,.variant childReturnTag519 (.variable 30)⟩]}}}

def openReturningChildProblem519 : FullProblem := liftProblem
  ⟨⟨openReturningChildCore519,⟨fun _ _ _ _ => none⟩⟩,openStructuralProblem519.old.root⟩

def openReturningChildChecked519 : CheckedTable openReturningChildCore519.current :=
  ⟨[positiveStructuralHead519],fun _ mem =>
    (List.mem_singleton.mp mem).symm ▸ open_structural_head_is_originally_ready519⟩

def openReturningChildPositions519 : Positions 4 :=
  {openLowerDefinedPositions519 with signs := [.variant fixtureTag517,.variant childReturnTag519]}

def openReturningChildReceipt519 :=
  produceOpenSignedReceipt519 openReturningChildProblem519 openReturningChildChecked519
    openReturningChildPositions519 openLowerDefinedRel519 onlyActualPlainTagVisit519

def openReturningChildSummary519 : Option (List Nat × List (Nat × List (CandidateVisitKey485 4)) ×
    List (Nat × Bool) × List Nat) := do
  let (coords,receipt) ← openReturningChildReceipt519
  let signed ← readOpenSignedRoster519 openReturningChildProblem519 openReturningChildChecked519
    openReturningChildPositions519 openLowerDefinedRel519 coords onlyActualPlainTagVisit519 receipt
  match gateOpenRoster519 openReturningChildProblem519 openReturningChildChecked519 openReturningChildPositions519
      openLowerDefinedRel519 coords onlyActualPlainTagVisit519 receipt with
  | some (.recursive ordinals) =>
    some (coords.map Fin.val,receipt.authoredTape.map (fun p => (p.1,p.2.paths.map candidateVisitKey485)),
      signed,ordinals)
  | _ => none

theorem real_nonpoint_request_can_have_a_safe_root_and_a_returning_actual_child519 :
    openReturningChildSummary519.map (fun x => (x.1,x.2.2.1,x.2.2.2)) = some ([0],[(0,true)],[0]) ∧
    openReturningChildSummary519.map (fun x => x.2.1) = some [(0,[exactOpenTagKey519])] := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
