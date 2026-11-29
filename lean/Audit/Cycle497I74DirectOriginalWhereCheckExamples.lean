import Yulang.GeneralDeclarativeI65I74DirectOriginalWhereCheck497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 12000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeWitnessOrigins350 (Table)
open RetainedFull445 (liftProblem FullProblem)

def dsOriginRows497 : List Origin := spanOrigins ++
  [⟨3,[333],openTerm 20 4 5⟩,⟨3,[444],openTerm 20 4 51⟩]
def directOriginalFixture497 : FullProblem :=
  liftProblem ((buildSpan tripletRows dsOriginRows497 [offRole,original,decoy,sibling]).get rfl)

def directedReady497 : OriginalAvailabilityWire497 := ⟨0,(0,1,2),.ready,literalDigest⟩
def directedPair497 : OriginalCenterConflictWire497 :=
  ⟨0,0,66,0,⟨0,20,1,2⟩,⟨⟨1,pairPayload⟩,.pair⟩⟩

theorem direct_report_matches_either_real_duplicate_origin_but_not_a_fake_tail497 :
    checkDirectOriginalWhereWire497 directOriginalFixture497 (tripletTable [77])
      (.availability directedReady497) = true ∧
    checkDirectOriginalWhereWire497 directOriginalFixture497 (tripletTable [77])
      (.availability {directedReady497 with originIndices := (0,3,2)}) = true ∧
    checkDirectOriginalWhereWire497 directOriginalFixture497 (tripletTable [77])
      (.availability {directedReady497 with originIndices := (0,4,2)}) = false ∧
    checkDirectOriginalWhereWire497 directOriginalFixture497 (tripletTable [77])
      (.availability {directedReady497 with originIndices := (0,99,2)}) = false ∧
    checkDirectOriginalWhereWire497 directOriginalFixture497 (tripletTable [77])
      (.availability {directedReady497 with index := 1}) = false := by decide +kernel

theorem direct_center_typed_report_is_bound_to_backed_head_and_real_coordinate497 :
    checkDirectOriginalWhereWire497 pairProblem (pointTable pairPayload [77]) (.mismatch directedPair497) = true ∧
    checkDirectOriginalWhereWire497 pairProblem (pointTable pairPayload [777]) (.mismatch directedPair497) = false ∧
    checkDirectOriginalWhereWire497 pairProblem (pointTable pairPayload [77])
      (.mismatch {directedPair497 with centerOrigin := ⟨0,20,1,21⟩}) = false ∧
    checkDirectOriginalWhereWire497 pairProblem (pointTable pairPayload [77])
      (.mismatch {directedPair497 with centerSlot := 3}) = false ∧
    checkDirectOriginalWhereWire497 wrongArityProblem (pointTable wrongArityPayload [77])
      (.mismatch {directedPair497 with backed := ⟨⟨1,wrongArityPayload⟩,.base .str⟩}) = false := by
  decide +kernel

theorem direct_raw_root_report_uses_no_forged_physical_attachment497 :
    let wrong : Table := ⟨[intRow 2000],[],[]⟩
    checkDirectOriginalWhereWire497 rawCycleProblem wrong .rawRootCycle = true ∧
    checkDirectOriginalWhereWire497 rawCycleProblem wrong (.availability directedReady497) = false ∧
    checkDirectOriginalWhereWire497 directOriginalFixture497 wrong .rawRootCycle = false ∧
    checkDirectOriginalWhereWire497 directOriginalFixture497 wrong (.availability directedReady497) = false := by
  decide +kernel

#print axioms direct_report_matches_either_real_duplicate_origin_but_not_a_fake_tail497
#print axioms direct_center_typed_report_is_bound_to_backed_head_and_real_coordinate497
#print axioms direct_raw_root_report_uses_no_forged_physical_attachment497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
