import ReceiptInputs657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C657Receipt
set_option maxRecDepth 32000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

theorem concrete_rows_strict657 :
    (∃ v, SourceRows activeArgument.body v ∧ ¬ subRow (v.atSlot .head) (v.atSlot .argument)) ∧
      (∃ v, SourceRows pureArgument.body v ∧ ¬ subRow (v.atSlot .head) (v.atSlot .argument)) := by
  exact ⟨⟨strictRows activeArgument.body "X",strict_rows_satisfy _ _,
    strict_rows_not_reverse _ _ (by simp [activeArgument,C656OrdinaryArgument.actualArgument,packet,C656OrdinaryArgument.callbackBody,BodyRow.lower])⟩,
    ⟨strictRows pureArgument.body "X",strict_rows_satisfy _ _,
    strict_rows_not_reverse _ _ (by simp [pureArgument,C657Pure.actualArgument,packet,BodyRow.lower])⟩⟩

#print axioms concrete_rows_strict657
end C657Receipt
