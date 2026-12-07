import Audit.I143C684Dual

namespace Yulang.I143.C684.DualNested
open C683 LayoutAudit LatticeAudit
open DualAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : DualResume.check (actual nested) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual nested) out) :
    ∃ a ∈ (DualResume.run (actual nested)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  DualResume.readback _ certificate out typed

end Yulang.I143.C684.DualNested

#print axioms Yulang.I143.C684.DualNested.certificate
#print axioms Yulang.I143.C684.DualNested.readback
