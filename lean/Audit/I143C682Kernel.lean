import Audit.I143C682Nested

/-! Actual decisions below are Lean elaboration by kernel-checked cbv,
not conclusions drawn from the companion runtime guards. -/
namespace Yulang.I143.C682.KernelAudit

open Actual (actual least)
open NestedAudit (exact_actual mixedInput fieldInput dayBoundary)
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)
open Yulang.Core.PresenceGeneration (Comp)

set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option cbv.maxSteps 1500000

theorem previous_pending : (NestedResume.base actual).residual.isSome = true := by cbv
theorem certificate : NestedResume.check actual = true := by cbv
theorem all_actual (out : Computation) :
    (∃ a ∈ (NestedResume.resume actual).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out) ↔ Comp.le Common.model (least 31) out :=
  exact_actual certificate out

end Yulang.I143.C682.KernelAudit

#print axioms Yulang.I143.C682.KernelAudit.previous_pending
#print axioms Yulang.I143.C682.KernelAudit.certificate
#print axioms Yulang.I143.C682.KernelAudit.all_actual
