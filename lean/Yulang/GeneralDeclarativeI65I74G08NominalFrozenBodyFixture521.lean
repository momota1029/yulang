import Yulang.GeneralDeclarativeI65I74G08FrozenGroupBody521
import Yulang.GeneralDeclarativeI65I74G08NominalCoverageMap521

set_option maxHeartbeats 45000000
set_option maxRecDepth 49000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open ResidualScope508.AuthoredJoinFixture510
open ResidualScope508 (ActualEventCell509)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open SourceSupport502 (SourceLedger502)

def oldActualNominalCell521 : ActualEventCell509 typedActualJoinProblem510 actualJoinRequest510 :=
  (readApprovedNominalWhole517 (p:=typedActualJoinProblem510) actualOriginalJoin510 actualJoinCheckedRegistry510
    approvedActualNominalWitness517).get (by decide +kernel)

def oldActualNominalTable521 : Table := ⟨actualJoinCore510.current.ordinary.equations,[],[]⟩

def oldActualNominalTableAttached521 : Attached actualJoinCore510.current.ordinary oldActualNominalTable521 :=
  (attach _ _).get (by decide +kernel)

def oldActualNominalLedger521 : SourceLedger502 typedActualJoinProblem510 where
  done := (· ∈ oldActualNominalTable521.released)
  backed := support oldActualNominalTableAttached521
  table := oldActualNominalTable521
  frames := []
  tableAttached := ⟨oldActualNominalTableAttached521⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff oldActualNominalTableAttached521 e).symm

def nominalFrozenPackets521 : List FrozenGroupWire521 :=
  [(.inr actualOriginalNominalReport521,[31,32,10,10,10])]

def runActualNominalFrozen521 (w : List FrozenGroupWire521) (report : Checker408.Result) :=
  checkFrozenGroupBodyReport521 oldActualNominalLedger521 oldActualNominalCell521.1.frame
    oldActualNominalCell521.2.node.checked.identified 0 w noActualNominalChildren520 report .nil

theorem the_fixed_nominal_receipt_accepts_the_exact_old_B6_body_with_distinct_prepared_bounds521 :
    runActualNominalFrozen521 nominalFrozenPackets521 expectedApprovedNominalReport520 = true ∧
    (oldActualNominalCell521.1.frame.captures.map
      (fun x => (x.1,literalWholeCaptureWord517 x.2))) = [(31,(61,10,62)),(32,(63,10,64))] := by
  decide +kernel

theorem nominal_whole_evidence_cannot_move_the_prepared_B6_payload_or_split_the_centers521 :
    runActualNominalFrozen521
      [(.inr {actualOriginalNominalReport521 with centers := [(31,7),(32,8)]},[31,32,10,10,10])]
      expectedApprovedNominalReport520 = false ∧
    runActualNominalFrozen521 nominalFrozenPackets521
      {expectedApprovedNominalReport520 with writes :=
        [{expectedApprovedNominalWrite520 with typedRhs := .node 0 [31,10,10,10] []}]} = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
