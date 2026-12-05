import ReceiptSingleton657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C657Receipt
set_option maxRecDepth 32000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

/-- The actual active and pure source each has a single eligible row
receipt. They cannot serve as substitutes for one another, even though
the written child and its header are the same. -/
theorem pure_active_receipts_separated657 :
    checkReceipt active call activeReceipt = true ∧ checkReceipt pureFiles call pureReceipt = true ∧
      checkReceipt active call pureReceipt = false ∧ checkReceipt pureFiles call activeReceipt = false := by
  have diff : activeReceipt ≠ pureReceipt := by
    intro same
    have body := congrArg (fun (x : Receipt) => x.argument.body) same
    change BodyRow.operation "E" "o" = BodyRow.pure at body
    contradiction
  refine ⟨(active_receipt_iff _).mpr rfl,(pure_receipt_iff _).mpr rfl,?_,?_⟩
  · exact Bool.eq_false_iff.mpr (fun w => diff ((active_receipt_iff _).mp w).symm)
  · exact Bool.eq_false_iff.mpr (fun w => diff ((pure_receipt_iff _).mp w))

#print axioms pure_active_receipts_separated657
end C657Receipt
