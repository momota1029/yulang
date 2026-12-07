import Audit.I143C682Default

namespace Yulang.I143.C682.RawKernel

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open DefaultAudit (rawInput)

set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option cbv.maxSteps 1800000

theorem certificate : DefaultResume.check rawInput = true := by cbv

theorem covers (out : Computation) (typed : Declarative rawInput out) :
    ∃ a ∈ (DefaultResume.resume rawInput).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  DefaultResume.readback _ certificate out typed

end Yulang.I143.C682.RawKernel

#print axioms Yulang.I143.C682.RawKernel.certificate
#print axioms Yulang.I143.C682.RawKernel.covers
