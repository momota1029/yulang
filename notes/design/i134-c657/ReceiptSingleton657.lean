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

private theorem singleton_receipt_exact {files : List OriginalFile} {q : OriginalOccurrence}
    {a : ArgumentRead} {head : HeadRead}
    (ingress : readInput files q = some ⟨a,[head]⟩) (r : Receipt) :
    checkReceipt files q r = true ↔ r = makeReceipt a head := by
  rw [check_receipt_exact]
  constructor
  · rintro ⟨p,h,rd,member,rfl⟩
    rw [ingress] at rd
    cases Option.some.inj rd
    change h ∈ [head] at member
    cases List.mem_singleton.mp member
    rfl
  · intro eq
    exact ⟨⟨a,[head]⟩,head,ingress,by simp,eq⟩

theorem active_receipt_iff (r : Receipt) :
    checkReceipt active call r = true ↔ r = activeReceipt :=
  singleton_receipt_exact read_active r

theorem pure_receipt_iff (r : Receipt) :
    checkReceipt pureFiles call r = true ↔ r = pureReceipt :=
  singleton_receipt_exact read_pure r

#print axioms active_receipt_iff
#print axioms pure_receipt_iff
end C657Receipt
