import Audit.I143C684Universal

namespace Yulang.I143.C684.UpperOriginal
open C683 LayoutAudit LatticeAudit
open UniversalAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : UpperResume.test (actual mixedFrames) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual mixedFrames) out) :
    ∃ a ∈ (UpperResume.run (actual mixedFrames)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  UpperResume.exact_readback _ certificate out typed

end Yulang.I143.C684.UpperOriginal

#print axioms Yulang.I143.C684.UpperOriginal.certificate
#print axioms Yulang.I143.C684.UpperOriginal.readback
