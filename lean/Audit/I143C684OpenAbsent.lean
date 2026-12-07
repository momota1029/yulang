import Audit.I143C684Open

namespace Yulang.I143.C684.OpenAbsent
open C683 LayoutAudit LatticeAudit
open OpenAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : OpenResume.check (actual absent) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual absent) out) :
    ∃ a ∈ (OpenResume.run (actual absent)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  OpenResume.readback _ certificate out typed

end Yulang.I143.C684.OpenAbsent

#print axioms Yulang.I143.C684.OpenAbsent.certificate
#print axioms Yulang.I143.C684.OpenAbsent.readback
