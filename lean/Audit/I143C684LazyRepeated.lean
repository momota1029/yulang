import Audit.I143C684Lazy

namespace Yulang.I143.C684.LazyRepeated
open C683 LayoutAudit LatticeAudit
open LazyAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : LazyResume.check (actual repeated) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual repeated) out) :
    ∃ a ∈ (LazyResume.run (actual repeated)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  LazyResume.readback _ certificate out typed

end Yulang.I143.C684.LazyRepeated

#print axioms Yulang.I143.C684.LazyRepeated.certificate
#print axioms Yulang.I143.C684.LazyRepeated.readback
