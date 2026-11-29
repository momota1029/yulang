import Yulang.GeneralDeclarativeI65I74ExactOriginalWhereWireSound497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 12000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarativeWitnessOrigins350 (Table)
open RetainedFull445 (liftProblem FullProblem)
open GeneralDeclarativeI65 (Origin)

def extWhereProblem497 : FullProblem :=
  liftProblem ((buildSpan tripletRows spanOrigins [offRole,original,decoy,sibling]).get rfl)
def extWhereDelay497 : OriginalAvailabilityWire497 := ⟨0,(0,1,2),.delayed,literalDigest⟩
def extPairMismatch497 : OriginalCenterConflictWire497 :=
  ⟨0,0,66,0,⟨0,20,1,2⟩,⟨⟨1,pairPayload⟩,.pair⟩⟩

theorem original_pending_wire_cannot_be_reused_after_release_or_at_another_occurrence497 :
    checkExactOriginalWhereWire497 extWhereProblem497 (tripletTable []) (.availability extWhereDelay497) = true ∧
    checkExactOriginalWhereWire497 extWhereProblem497 (tripletTable [77]) (.availability extWhereDelay497) = false ∧
    checkExactOriginalWhereWire497 extWhereProblem497 (tripletTable [77])
      (.availability {extWhereDelay497 with state := .ready}) = true ∧
    checkExactOriginalWhereWire497 extWhereProblem497 (tripletTable [])
      (.availability {extWhereDelay497 with index := 2}) = false ∧
    checkExactOriginalWhereWire497 extWhereProblem497 (tripletTable [])
      (.availability {extWhereDelay497 with originIndices := (0,2,1)}) = false ∧
    checkExactOriginalWhereWire497 extWhereProblem497 (tripletTable [])
      (.availability {extWhereDelay497 with whereDigest := {literalDigest with occurrence := [61,0]}}) = false := by
  decide +kernel

theorem exact_typed_mismatch_wire_checks_source_equation_and_semantic_tag497 :
    checkExactOriginalWhereWire497 pairProblem (pointTable pairPayload [77])
      (.mismatch extPairMismatch497) = true ∧
    checkExactOriginalWhereWire497 pairProblem (pointTable pairPayload [])
      (.mismatch extPairMismatch497) = false ∧
    checkExactOriginalWhereWire497 pairProblem (pointTable pairPayload [77])
      (.mismatch {extPairMismatch497 with backed := ⟨⟨1,pairPayload⟩,.records⟩}) = false ∧
    checkExactOriginalWhereWire497 pairProblem (pointTable pairPayload [77])
      (.mismatch {extPairMismatch497 with backed := ⟨⟨2,pairPayload⟩,.pair⟩}) = false ∧
    checkExactOriginalWhereWire497 pairProblem (pointTable pairPayload [77])
      (.mismatch {extPairMismatch497 with clause := 7}) = false := by
  decide +kernel

theorem exact_root_wire_has_priority_over_the_local_and_the_physically_invalid497 :
    let wrong : Table := ⟨[intRow 211],[],[]⟩
    checkExactOriginalWhereWire497 rawCycleProblem wrong .rawRootCycle = true ∧
    checkExactOriginalWhereWire497 rawCycleProblem wrong (.availability {extWhereDelay497 with index := 1}) = false ∧
    checkExactOriginalWhereWire497 extWhereProblem497 wrong .rawRootCycle = false ∧
    checkExactOriginalWhereWire497 extWhereProblem497 wrong (.availability extWhereDelay497) = false := by
  decide +kernel

#print axioms original_pending_wire_cannot_be_reused_after_release_or_at_another_occurrence497
#print axioms exact_typed_mismatch_wire_checks_source_equation_and_semantic_tag497
#print axioms exact_root_wire_has_priority_over_the_local_and_the_physically_invalid497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
