import Yulang.GeneralDeclarativeI65I74I107SourceCentreGroups554
import Yulang.GeneralDeclarativeI65I74I107OriginalSlotOrder554

namespace Yulang.I107FixedGoals550.OriginalSharedPackets554

open GeneralDeclarativeI65 (Fits)
open Yulang.G20OriginalEnd534.ActualRawThree
open OriginalSlotOrder554 (orderedWindowSlots554)

def oneCentre554 (_ : Fin 2) : Fin 1 := 0

def sharedOrderedWindows554 (j : Fin 1) : List OrdinaryWindow553 :=
  groupWindowsBySourceCentre554 oneCentre554 orderedWindowSlots554 j

def originalPosition554 (i : Nat) : Nat := if i = 0 ∨ i = 3 then 0 else 1

def sharedSourceReceipts554 (j : Fin 1) : CrossMatrix553 (sharedOrderedWindows554 j) :=
  fun i k => [2 * originalPosition554 i.val + originalPosition554 k.val]

def omitCrossSlotReceipts554 (j : Fin 1) : CrossMatrix553 (sharedOrderedWindows554 j) :=
  fun i k => if i.val / 2 = k.val / 2 then sharedSourceReceipts554 j i k else []

theorem the_four_original_facts_certify_the_shared_group_but_omitting_cross_slot_receipts_fails554 :
    checkSourceCrossMatrix553 s originalOrdinaryFacts20 (sharedOrderedWindows554 0) (sharedSourceReceipts554 0) = true ∧
    checkSourceCrossMatrix553 s originalOrdinaryFacts20 (sharedOrderedWindows554 0) (omitCrossSlotReceipts554 0) = false := by
  decide +kernel

theorem the_two_reordered_actual_leaf_columns_can_have_one_shared_centre_in_a_fitting_model554 :
    Fits s fitModel ∧
    FitsLinkedSourceCentres554 fitModel.assignment oneCentre554 orderedWindowSlots554
      (fun j => lowerUnion553 (sharedOrderedWindows554 j)) := by
  have fit := current_three_level_sample_has_a_fitting_model_and_no_native_center.1
  refine ⟨fit,attested_group_cross_bounds_supply_a_written_tuple_for_the_supplied_centre_links554 oneCentre554
    orderedWindowSlots554 s originalOrdinaryFacts20 sharedSourceReceipts554 ?_ fitModel fit⟩
  intro j
  have j0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  subst j
  exact the_four_original_facts_certify_the_shared_group_but_omitting_cross_slot_receipts_fails554.1

end Yulang.I107FixedGoals550.OriginalSharedPackets554
