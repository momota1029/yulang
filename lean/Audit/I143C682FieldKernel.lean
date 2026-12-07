import Audit.I143C682Nested

namespace Yulang.I143.C682.FieldKernel

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.Core.PresenceGeneration (Comp)

set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option cbv.maxSteps 1800000

theorem certificate : NestedResume.check NestedAudit.fieldInput = true := by cbv

theorem covers (out : Computation) (typed : Declarative NestedAudit.fieldInput out) :
    ∃ a ∈ (NestedResume.resume NestedAudit.fieldInput).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  NestedResume.readback _ certificate out typed

end Yulang.I143.C682.FieldKernel

#print axioms Yulang.I143.C682.FieldKernel.certificate
#print axioms Yulang.I143.C682.FieldKernel.covers
