import Yulang.GeneralDeclarativeI65I74DirectOriginalWhereSemantics497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 12000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeWhere319 (Capture)
open RetainedFull445 (liftProblem FullProblem)

def framePlacement497 : Placement :=
  ⟨fun cl n => ⟨cl.id+n+11,cl.id+n+12,cl.id+n+13⟩,fun cl n => cl.id+n+14⟩
def frameReceiptProblem497 : FullProblem :=
  liftProblem ((buildSpan tripletRows spanOrigins [offRole,original,decoy,sibling]).get rfl)

theorem checked_ready_wire_points_to_the_actual_where_clause_without_issuing_it497 :
    ∃ f : AuthoredBodyFrame393 frameReceiptProblem497.old.state.core frameReceiptProblem497.old.root,
      f.decl = original ∧ f.ordinal = 1 ∧
      frameWhereKids400 f = [⟨[61,89,0],⟨7,[⟨2,5,8⟩],[]⟩⟩] := by
  let w : OriginalAvailabilityWire497 := ⟨0,(0,1,2),.ready,literalDigest⟩
  have checked : checkDirectOriginalWhereWire497 frameReceiptProblem497 (tripletTable [77])
    (.availability w) = true := by decide +kernel
  obtain ⟨_,r,f,eq,cell,frame,canon,_,_⟩ :=
    accepted_direct_availability_retains_its_source_frame_and_every_fitting_model497 framePlacement497 checked
  have whereKey : originalWhereDigest496 frameReceiptProblem497 r.span r.claim = literalDigest :=
    canon.symm.trans (congrArg OriginalAvailabilityWire497.whereDigest eq)
  have lower : r.span.tail.lower = 2 := congrArg OriginalWhereDigest496.lower whereKey
  have center : r.span.tail.center = 5 := congrArg OriginalWhereDigest496.center whereKey
  have upper : r.span.tail.upper = 8 := congrArg OriginalWhereDigest496.upper whereKey
  have tail : r.span.tail = (⟨2,5,8⟩ : Capture) := by
    rcases h : r.span.tail with ⟨l,c,u⟩
    rw [h] at lower center upper
    cases lower; cases center; cases upper; rfl
  have realVisible : (CandidateTape485.visible485 frameReceiptProblem497)[0]? = some original := by
    decide +kernel
  have realDecl : f.decl = original := Option.some.inj (cell.1.symm.trans realVisible)
  have actualOrdinal : r.claim.ordinal = 1 := congrArg OriginalWhereDigest496.ordinal whereKey
  refine ⟨f,realDecl,frame.2.1.trans actualOrdinal,?_⟩
  rw [frame.2.2.2.2.2]
  simp only [spanWhereQuery494,tail]
  rfl

#print axioms checked_ready_wire_points_to_the_actual_where_clause_without_issuing_it497

#print axioms accepted_direct_availability_retains_its_source_frame_and_every_fitting_model497
#print axioms accepted_direct_typed_mismatch_refutes_its_own_authored_head497
#print axioms actual_direct_local_read_and_mismatch_cannot_share_a_fitting_cell497
#print axioms direct_checked_raw_root_reconstructs_the_existing_rejection497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
