import Audit.I143C684Universal

namespace Yulang.I143.C684.UpperSwapped
open C683 LayoutAudit LatticeAudit
open UniversalAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : UpperResume.test (actual swapped) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual swapped) out) :
    ∃ a ∈ (UpperResume.run (actual swapped)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  UpperResume.exact_readback _ certificate out typed

end Yulang.I143.C684.UpperSwapped

#print axioms Yulang.I143.C684.UpperSwapped.certificate
#print axioms Yulang.I143.C684.UpperSwapped.readback
