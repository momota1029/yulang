import Yulang.GeneralDeclarativeI65I74DirectWhereWireDeterminacy497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 12000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open RetainedFull445 (liftProblem FullProblem)
open GeneralDeclarativeWitnessOrigins350 (Table)
open GeneralDeclarativeI65 (Origin)

def differingOriginsForDirect497 : List Origin :=
  pointOrigins ++ [⟨0,[42],openTerm 20 1 3⟩]
def differingRowsForDirect497 : GeneralDeclarativeHead320.State :=
  {pointRaw with equations := (pointRaw).equations ++ [openRow 0 20 1 3]}
def differingDirectProblem497 : FullProblem :=
  liftProblem ((sourceBuild [original] differingRowsForDirect497 differingOriginsForDirect497 [90] ⟨0,0,0⟩).get rfl)
def onlyDirectInt497 : Table := ⟨[intRow 1],[],[]⟩
def differingDirectLeft497 : OriginalAvailabilityWire497 :=
  ⟨0,(0,0,0),.delayed,⟨0,66,[90,0],2,2,2⟩⟩
def differingDirectRight497 : OriginalAvailabilityWire497 :=
  ⟨0,(1,1,1),.delayed,⟨0,66,[90,0],3,3,3⟩⟩

theorem direct_distinguishes_two_incompatible_original_receipts_in_a_nonfitting_problem497 :
    checkDirectOriginalWhereWire497 differingDirectProblem497 onlyDirectInt497
      (.availability differingDirectLeft497) = true ∧
    checkDirectOriginalWhereWire497 differingDirectProblem497 onlyDirectInt497
      (.availability differingDirectRight497) = true ∧
    checkDirectOriginalWhereWire497 differingDirectProblem497 onlyDirectInt497
      (.availability {differingDirectRight497 with originIndices := (0,0,0)}) = false ∧
    (∀ m : I72.Model, ¬ Fits differingDirectProblem497.old.state m) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro m fit
  have left : OriginalOriginPoint497 differingDirectProblem497.old.state.core.origins 0 ⟨0,20,1,2⟩ :=
    ⟨⟨0,[22],openTerm 20 1 2⟩,rfl,rfl,rfl⟩
  have right : OriginalOriginPoint497 differingDirectProblem497.old.state.core.origins 0 ⟨1,20,1,3⟩ :=
    ⟨⟨0,[42],openTerm 20 1 3⟩,rfl,rfl,rfl⟩
  have contrary := (a_fitting_native_slot_has_one_open_origin_payload497 m fit left right).2.2
  contradiction

#print axioms a_direct_report_has_only_one_wire_at_the_same_exact_physical_position497
#print axioms two_accepted_availability_wires_at_one_fitting_cell_have_the_same_where_state497
#print axioms direct_distinguishes_two_incompatible_original_receipts_in_a_nonfitting_problem497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
