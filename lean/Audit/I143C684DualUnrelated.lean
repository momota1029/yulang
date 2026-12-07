import Audit.I143C684Dual

namespace Yulang.I143.C684.DualUnrelated
open C683 LayoutAudit LatticeAudit
open DualAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : DualResume.check (actual unrelated) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual unrelated) out) :
    ∃ a ∈ (DualResume.run (actual unrelated)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  DualResume.readback _ certificate out typed

end Yulang.I143.C684.DualUnrelated

#print axioms Yulang.I143.C684.DualUnrelated.certificate
#print axioms Yulang.I143.C684.DualUnrelated.readback
