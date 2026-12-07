import Audit.I143C684Split

namespace Yulang.I143.C684.SplitReverse
open C683 LayoutAudit LatticeAudit
open SplitAudit (reverse)
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : SplitResume.check (actual reverse) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual reverse) out) :
    ∃ a ∈ (SplitResume.run (actual reverse)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  SplitResume.readback _ certificate out typed

end Yulang.I143.C684.SplitReverse

#print axioms Yulang.I143.C684.SplitReverse.certificate
#print axioms Yulang.I143.C684.SplitReverse.readback
