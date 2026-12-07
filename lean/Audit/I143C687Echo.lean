import Yulang.I143EchoControls687

namespace Yulang.I143.C687.EchoAudit
open EchoApply
open Yulang.I142.C677 (Declarative infer)
open Yulang.I141.C675 (Outcome)
open Yulang.I143.C678 (resume)
open CommonEffectRequestGeneration (Computation)

#guard (infer input).residual.isSome
#guard (resume input).alternatives.length == 1
#guard (SpineResume.run input).alternatives.length == 1
#guard (SpineResume.run wrongArgument).alternatives.isEmpty
#guard (SpineResume.run missingFunction).residual.isSome

theorem verified_check : DeferredReceipt.checked input = true := by cbv

theorem exact_scope (out : Computation) : Declarative input out ↔
    ∃ a ∈ (resume input).alternatives,
      ∃ (rr : a.RParameters) (vv : a.VParameters), Common.CompEquivalent (a.instantiate rr vv) out :=
  receipt verified_check out

theorem actual_return_witness :
    ∃ a ∈ (resume input).alternatives,
      ∃ (rr : a.RParameters) (vv : a.VParameters), Common.CompEquivalent (a.instantiate rr vv) minimum :=
  (exact_scope minimum).mp minimum_typed

theorem bad_argument_rejected : resume wrongArgument = .rejected := by cbv

end Yulang.I143.C687.EchoAudit

#print axioms Yulang.I143.C687.DeferredReceipt.actual_members
#print axioms Yulang.I143.C687.DeferredReceipt.checked_readback
#print axioms Yulang.I143.C687.EchoApply.requested_bound
#print axioms Yulang.I143.C687.EchoApply.arm_bound
#print axioms Yulang.I143.C687.EchoApply.declarative_exact
#print axioms Yulang.I143.C687.EchoApply.minimum_typed
#print axioms Yulang.I143.C687.EchoApply.receipt
#print axioms Yulang.I143.C687.EchoControls.no_function
#print axioms Yulang.I143.C687.EchoControls.wrong_arg
#print axioms Yulang.I143.C687.EchoControls.cannot_erase_continuation
#print axioms Yulang.I143.C687.EchoAudit.verified_check
#print axioms Yulang.I143.C687.EchoAudit.exact_scope
#print axioms Yulang.I143.C687.EchoAudit.actual_return_witness
#print axioms Yulang.I143.C687.EchoAudit.bad_argument_rejected
