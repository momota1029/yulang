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

/-- The lexical checker accepts every physically loaded row's receipt,
including the hidden row. That is intentionally not a selection receipt. -/
theorem side_receipt_iff (s : C657.Side) (r : Receipt) :
    checkReceipt (C657.files s) call r = true ↔
      ∃ h ∈ C657.heads s, r = makeReceipt activeArgument h := by
  rw [check_receipt_exact]
  constructor
  · rintro ⟨p,h,rd,mem,rfl⟩
    rw [read_side] at rd
    cases Option.some.inj rd
    exact ⟨h,mem,rfl⟩
  · rintro ⟨h,mem,eq⟩
    exact ⟨C657.inp s,h,read_side s,mem,eq⟩

theorem hidden_receipt_valid657 :
    checkReceipt (C657.files .hidden) call (makeReceipt activeArgument C657.hidHead) = true :=
  (side_receipt_iff _ _).mpr ⟨_,by simp [C657.heads],rfl⟩

#print axioms hidden_receipt_valid657
end C657Receipt
