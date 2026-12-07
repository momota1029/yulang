import Audit.I143C684Directional

namespace Yulang.I143.C684.DirectionalReverse
open C683 LayoutAudit LatticeAudit
open DirectionalAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : DirectionalResume.check (actual reversedUse) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual reversedUse) out) :
    ∃ a ∈ (DirectionalResume.run (actual reversedUse)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  DirectionalResume.readback _ certificate out typed

end Yulang.I143.C684.DirectionalReverse

#print axioms Yulang.I143.C684.DirectionalReverse.certificate
#print axioms Yulang.I143.C684.DirectionalReverse.readback
