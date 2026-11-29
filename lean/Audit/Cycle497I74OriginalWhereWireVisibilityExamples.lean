import Yulang.GeneralDeclarativeI65I74OriginalWhereWireVisibility497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarativeWitnessOrigins350 (Table)
open RetainedFull445 (liftProblem FullProblem)

def newWireFixture497 : FullProblem :=
  liftProblem ((buildSpan tripletRows spanOrigins [offRole,original,decoy,sibling]).get rfl)
def newWireReady497 : OriginalAvailabilityWire497 := ⟨0,(0,1,2),.ready,literalDigest⟩
def authoredReorderedAndDuplicated497 : Table :=
  ⟨[lowerAlias,spanCenter,intRow 4,lowerValue,spanUpper,spanCenter,intRow 4],
    [(lowerAlias,199),(lowerAlias,200)],[]⟩

theorem ready_literal_wire_ignores_duplicate_and_reordered_backing_representation497 :
    checkDirectOriginalWhereWire497 newWireFixture497 (tripletTable [77]) (.availability newWireReady497) = true ∧
    checkDirectOriginalWhereWire497 newWireFixture497 authoredReorderedAndDuplicated497
      (.availability newWireReady497) = true ∧
    checkDirectOriginalWhereWire497 newWireFixture497 authoredReorderedAndDuplicated497
      (.availability {newWireReady497 with state := .delayed}) = false := by
  decide +kernel

def newWireMismatch497 : OriginalCenterConflictWire497 := ⟨0,0,66,0,⟨0,20,1,2⟩,⟨⟨1,pairPayload⟩,.pair⟩⟩
def authoredPair497 : Table := ⟨[⟨1,pairPayload⟩,⟨1,pairPayload⟩],[(⟨1,pairPayload⟩,45)],[]⟩

theorem same_positive_typed_witness_reads_the_same_real_equation_in_both_encodings497 :
    checkDirectOriginalWhereWire497 pairProblem (pointTable pairPayload [77]) (.mismatch newWireMismatch497) = true ∧
    checkDirectOriginalWhereWire497 pairProblem authoredPair497 (.mismatch newWireMismatch497) = true ∧
    checkDirectOriginalWhereWire497 pairProblem (pointTable pairPayload [45]) (.mismatch newWireMismatch497) = false := by
  decide +kernel

#print axioms the_same_visible_rows_accept_the_same_exact_original_wires497
#print axioms a_checked_positive_original_mismatch_wire_persists_under_visibility_growth497
#print axioms availability_wire_transport_never_changes_the_original_digest497
#print axioms ready_literal_wire_ignores_duplicate_and_reordered_backing_representation497
#print axioms same_positive_typed_witness_reads_the_same_real_equation_in_both_encodings497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
