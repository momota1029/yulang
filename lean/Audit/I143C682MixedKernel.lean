import Audit.I143C682Nested

namespace Yulang.I143.C682.MixedKernel

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.Core.PresenceGeneration (Comp)

set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option cbv.maxSteps 1800000

theorem certificate : NestedResume.check NestedAudit.mixedInput = true := by cbv

theorem covers (out : Computation) (typed : Declarative NestedAudit.mixedInput out) :
    ∃ a ∈ (NestedResume.resume NestedAudit.mixedInput).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  NestedResume.readback _ certificate out typed

end Yulang.I143.C682.MixedKernel

#print axioms Yulang.I143.C682.MixedKernel.certificate
#print axioms Yulang.I143.C682.MixedKernel.covers
