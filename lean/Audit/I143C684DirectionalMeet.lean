import Audit.I143C684Directional

namespace Yulang.I143.C684.DirectionalMeet
open C683 LayoutAudit LatticeAudit
open DirectionalAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : DirectionalResume.check (actual absorbedMeet) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual absorbedMeet) out) :
    ∃ a ∈ (DirectionalResume.run (actual absorbedMeet)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  DirectionalResume.readback _ certificate out typed

end Yulang.I143.C684.DirectionalMeet

#print axioms Yulang.I143.C684.DirectionalMeet.certificate
#print axioms Yulang.I143.C684.DirectionalMeet.readback
