import Yulang.GeneralDeclarativeI65I74G08ApprovedNominalRead517
import Yulang.GeneralDeclarativeI65I74G07TaggedSourceFixtures510

set_option maxHeartbeats 24000000
set_option maxRecDepth 45000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open ResidualScope508.AuthoredJoinFixture510

def approvedActualNominalWitness517 : NominalWholeWitness517 :=
  ⟨actualJoinRequest510.occurrence,0,approvedOriginalJoinedCenters517 actualOriginalJoin510⟩

def splitActualNominalWitness517 : NominalWholeWitness517 :=
  let actual := actualOriginalJoin510.authored.head
  {approvedActualNominalWitness517 with
    centers := [(actual.firstBinder,actual.firstValue),(actual.lastBinder,actual.lastValue)]}

theorem actual_approved_nominal_keeps_the_literal_old_B6_write_and_has_no_split_route517 :
    (readApprovedNominalWhole517 (p:=typedActualJoinProblem510) actualOriginalJoin510
      actualJoinCheckedRegistry510 approvedActualNominalWitness517).map
      (fun e => (Check408.encodedEventWrites e.1).map
        (fun w => (w.occurrence,w.declarationOrdinal,w.outputOrdinal,w.target.target))) =
      some [([191,3],0,0,60)] ∧
    (readApprovedNominalWhole517 (p:=typedActualJoinProblem510) actualOriginalJoin510
      actualJoinCheckedRegistry510 splitActualNominalWitness517).isSome = false ∧
    (readApprovedNominalWhole517 (p:=typedActualJoinProblem510) actualOriginalJoin510
      actualJoinCheckedRegistry510 {approvedActualNominalWitness517 with occurrence := [191,4]}).isSome =
      false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
