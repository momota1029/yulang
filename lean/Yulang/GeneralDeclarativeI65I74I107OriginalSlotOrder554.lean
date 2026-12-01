import Yulang.GeneralDeclarativeI65I74I107MultipleValueSlots554

namespace Yulang.I107FixedGoals550.OriginalSlotOrder554
open GeneralDeclarativeI65 (Fits)
open Yulang.G20OriginalEnd534.ActualRawThree
open OriginalOrdinaryBlock553 (realWindows553 realCrossReceipts553)

def realWindowsReversed554 : List OrdinaryWindow553 :=
  [(.var (loSlot true),.var (hiSlot true)),(.var (loSlot false),.var (hiSlot false))]

def orderedWindowSlots554 : WindowsBySlot554 2 :=
  fun k => if k.val = 0 then realWindows553 else realWindowsReversed554

def orientedIndex554 (k : Fin 2) (i : Fin (orderedWindowSlots554 k).length) : Nat :=
  if k.val = 0 then i.val else 1-i.val

def properlyOrientedSlotReceipts554 : SourcePacketBySlot554 orderedWindowSlots554 :=
  fun k i j => [2*orientedIndex554 k i+orientedIndex554 k j]

def blindlyCopiedSlotReceipts554 : SourcePacketBySlot554 orderedWindowSlots554 :=
  fun _ i j => [2*i.val+j.val]

def mismatchedWindowsSlots554 : WindowsBySlot554 2 :=
  fun k => if k.val = 0 then realWindows553 else [bottomClosedWindow553,fullWindow553,topClosedWindow553]

theorem current_raw_leaf_receipts_accept_two_orders_only_with_correct_index_routing554 :
    checkSourceSlots554 s originalOrdinaryFacts20 orderedWindowSlots554 properlyOrientedSlotReceipts554 = true ∧
    checkSourceSlots554 s originalOrdinaryFacts20 orderedWindowSlots554 blindlyCopiedSlotReceipts554 = false := by
  decide +kernel

theorem the_checked_two_coordinate_vector_has_a_genuine_fitting_model554 :
    Fits s fitModel ∧
    CommonValuesBySlot554 fitModel.assignment orderedWindowSlots554 (canonicalValuesBySlot554 orderedWindowSlots554) := by
  have fit := current_three_level_sample_has_a_fitting_model_and_no_native_center.1
  exact ⟨fit, the_same_written_tuple_works_in_every_model_fitting_the_checked_source554
    s originalOrdinaryFacts20 orderedWindowSlots554 properlyOrientedSlotReceipts554
    current_raw_leaf_receipts_accept_two_orders_only_with_correct_index_routing554.1 fitModel fit⟩

theorem an_actual_fit_for_the_first_slot_cannot_rescue_an_infeasible_second_slot554 :
    (∃ t, OneTypeForWindows553 fitModel.assignment (mismatchedWindowsSlots554 ⟨0,by decide⟩) t) ∧
    (∀ packets, checkSourceSlots554 s originalOrdinaryFacts20 mismatchedWindowsSlots554 packets = false) := by
  constructor
  · exact ⟨_,OriginalOrdinaryBlock553.the_original_two_windows_have_the_same_constructed_type_in_a_genuine_fitting_state553.2⟩
  · intro packets
    exact an_infeasible_registered_slot_blocks_every_certificate_even_when_other_slots_fit554
      s originalOrdinaryFacts20 mismatchedWindowsSlots554 ⟨1,by decide⟩ fitModel
      current_three_level_sample_has_a_fitting_model_and_no_native_center.1
      (the_two_verified_adjacent_invariant_steps_do_not_supply_a_witness_for_all_three553 fitModel.assignment).2.2 packets

end Yulang.I107FixedGoals550.OriginalSlotOrder554
