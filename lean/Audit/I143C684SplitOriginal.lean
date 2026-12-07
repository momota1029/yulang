import Audit.I143C684Split

namespace Yulang.I143.C684.SplitOriginal
open C683 LayoutAudit LatticeAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : SplitResume.check (actual closedMismatch) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual closedMismatch) out) :
    ∃ a ∈ (SplitResume.run (actual closedMismatch)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  SplitResume.readback _ certificate out typed

end Yulang.I143.C684.SplitOriginal

#print axioms Yulang.I143.C684.SplitOriginal.certificate
#print axioms Yulang.I143.C684.SplitOriginal.readback
