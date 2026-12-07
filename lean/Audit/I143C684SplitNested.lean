import Audit.I143C684Split

namespace Yulang.I143.C684.SplitNested
open C683 LayoutAudit LatticeAudit
open SplitAudit (outer)
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : SplitResume.check (actual outer) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual outer) out) :
    ∃ a ∈ (SplitResume.run (actual outer)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  SplitResume.readback _ certificate out typed

end Yulang.I143.C684.SplitNested

#print axioms Yulang.I143.C684.SplitNested.certificate
#print axioms Yulang.I143.C684.SplitNested.readback
