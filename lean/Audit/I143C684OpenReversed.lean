import Audit.I143C684Open

namespace Yulang.I143.C684.OpenReversed
open C683 LayoutAudit LatticeAudit
open OpenAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : OpenResume.check (actual reversed) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual reversed) out) :
    ∃ a ∈ (OpenResume.run (actual reversed)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  OpenResume.readback _ certificate out typed

end Yulang.I143.C684.OpenReversed

#print axioms Yulang.I143.C684.OpenReversed.certificate
#print axioms Yulang.I143.C684.OpenReversed.readback
