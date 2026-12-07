import Audit.I143C684Mixed

namespace Yulang.I143.C684.MixedPromote
open C683 LayoutAudit LatticeAudit
open MixedAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : MixedResume.check (actual promote) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual promote) out) :
    ∃ a ∈ (MixedResume.run (actual promote)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  MixedResume.readback _ certificate out typed

end Yulang.I143.C684.MixedPromote

#print axioms Yulang.I143.C684.MixedPromote.certificate
#print axioms Yulang.I143.C684.MixedPromote.readback
