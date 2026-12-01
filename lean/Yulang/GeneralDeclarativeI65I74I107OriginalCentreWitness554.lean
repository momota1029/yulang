import Yulang.GeneralDeclarativeI65I74I107PinnedSourceCentre554
import Yulang.GeneralDeclarativeI65I74I107OriginalSharedPackets554

namespace Yulang.I107FixedGoals550.OriginalCentreWitness554

open GeneralDeclarativeI65 (Fits)
open Yulang.G20OriginalEnd534.ActualRawThree
open OriginalSlotOrder554 (orderedWindowSlots554 orientedIndex554)
open OriginalSharedPackets554 (oneCentre554)

def sameCentre31Receipts554 : CentreEndpointReceipts554 orderedWindowSlots554 :=
  fun k i => if orientedIndex554 k i = 0 then ([4],[0]) else ([6],[1])

theorem original_ordinary_endpoint_facts_validate_variable31_but_not_the_same_receipts_for35_554 :
    checkPinnedSourceCentres554 s originalOrdinaryFacts20 oneCentre554 (fun _ => 31)
      orderedWindowSlots554 sameCentre31Receipts554 = true ∧
    checkPinnedSourceCentres554 s originalOrdinaryFacts20 oneCentre554 (fun _ => 35)
      orderedWindowSlots554 sameCentre31Receipts554 = false := by
  decide +kernel

theorem the_original_ordinary_variable31_itself_fits_both_reordered_columns554 :
    Fits s fitModel ∧ FitsLinkedSourceCentres554 fitModel.assignment oneCentre554 orderedWindowSlots554
      (fun _ => .var 31) := by
  have fit := current_three_level_sample_has_a_fitting_model_and_no_native_center.1
  exact ⟨fit,accepted_pinned_receipts_show_that_the_original_centre_variable_itself_fits554
    s originalOrdinaryFacts20 oneCentre554 (fun _ => 31) orderedWindowSlots554 sameCentre31Receipts554
    original_ordinary_endpoint_facts_validate_variable31_but_not_the_same_receipts_for35_554.1 fitModel fit⟩

end Yulang.I107FixedGoals550.OriginalCentreWitness554
