import Yulang.I143GuardedUnionBridge689

/-! Fully kernel-checked closed profile for declaration 71. Use the
36 individual finite cases rather than reduce the whole roster in a
single tactic step. No claim about an unchecked declaration follows. -/
namespace Yulang.I143.C689.OneStructuredMenu
open Yulang.I143.C687
open StructuredKeys (Shape Class)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
set_option cbv.maxSteps 2500000 in
theorem all_36 (a : Shape) :
    DirectReceipt.checked (FixedSend.input (Class.key ⟨71,a⟩) a.term) = true := by
  cases a with
  | atom b => cases b <;> cbv
  | pair b c => cases b <;> cases c <;> cbv
  | arrow b c => cases b <;> cases c <;> cbv

theorem ready : StructuredProfile.check [71] = true := by
  apply List.all_eq_true.mpr
  intro k mem
  have same := List.mem_singleton.mp mem
  subst k
  apply List.all_eq_true.mpr
  intro a _
  exact all_36 a

end Yulang.I143.C689.OneStructuredMenu
