import Audit.I143C684Lazy

namespace Yulang.I143.C684.LazyIgnored
open C683 LayoutAudit LatticeAudit
open LazyAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : LazyResume.check (actual ignored) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual ignored) out) :
    ∃ a ∈ (LazyResume.run (actual ignored)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  LazyResume.readback _ certificate out typed

end Yulang.I143.C684.LazyIgnored

#print axioms Yulang.I143.C684.LazyIgnored.certificate
#print axioms Yulang.I143.C684.LazyIgnored.readback
