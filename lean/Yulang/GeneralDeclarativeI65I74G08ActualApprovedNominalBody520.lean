import Yulang.GeneralDeclarativeI65I74G08ApprovedNominalBody520

set_option maxHeartbeats 46000000
set_option maxRecDepth 51000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open ResidualScope508.AuthoredJoinFixture510
open GeneralDeclarativeWitnessTree349 (dictionaryTree)
open CommonRoleOutermostResolver (Dictionary)
open ResidualScope508 (ReadActualEvents509)

def approvedNominalDictionary520 : Dictionary := .node 92 []

def expectedApprovedNominalWrite520 : Check408.Write :=
  ⟨[191,3],0,0,⟨0,60⟩,originalB6JoinBody510,.node 0 [31,61,10,62] []⟩

def expectedApprovedNominalReport520 : Checker408.Result :=
  ⟨dictionaryTree approvedNominalDictionary520,.selected approvedNominalDictionary520,
    [expectedApprovedNominalWrite520]⟩

def noActualNominalChildren520 : ReadActualEvents509 typedActualJoinProblem510 := fun _ _ => none

def runActualApprovedNominalBody520 (witness : NominalWholeWitness517) (report : Checker408.Result) :=
  checkApprovedNominalLiteralReport520 (p:=typedActualJoinProblem510)
    actualOriginalJoin510 rfl actualJoinCheckedRegistry510 witness noActualNominalChildren520 report .nil

theorem the_actual_preselected_nominal_event_emits_its_original_literal_report_with_both_prepared_bounds520 :
    runActualApprovedNominalBody520 approvedActualNominalWitness517 expectedApprovedNominalReport520 = true := by
  decide +kernel

theorem nominal_literal_report_never_replaces_the_old_shared_center_with_an_arm_or_changes_its_target520 :
    runActualApprovedNominalBody520 splitActualNominalWitness517 expectedApprovedNominalReport520 = false ∧
    runActualApprovedNominalBody520 {approvedActualNominalWitness517 with occurrence := [191,4]}
      expectedApprovedNominalReport520 = false ∧
    runActualApprovedNominalBody520 approvedActualNominalWitness517
      {expectedApprovedNominalReport520 with writes := [{expectedApprovedNominalWrite520 with typedRhs := .node 0 [31,61,7,62] []}]} = false ∧
    runActualApprovedNominalBody520 approvedActualNominalWitness517
      {expectedApprovedNominalReport520 with writes := [{expectedApprovedNominalWrite520 with target := ⟨0,10⟩}]} =
      false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
