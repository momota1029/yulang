import Audit.I143C683Compatible

namespace Yulang.I143.C683.CompatibleOneSided
open LayoutAudit CompatibleAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option cbv.maxSteps 10000000

theorem certificate : CompatibleResume.check (actual oneSidedOpen) = true := by cbv

theorem covers (out : Computation) (typed : Declarative (actual oneSidedOpen) out) :
    ∃ a ∈ (CompatibleResume.resume (actual oneSidedOpen)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  CompatibleResume.readback _ certificate out typed

end Yulang.I143.C683.CompatibleOneSided

#print axioms Yulang.I143.C683.CompatibleOneSided.certificate
#print axioms Yulang.I143.C683.CompatibleOneSided.covers
