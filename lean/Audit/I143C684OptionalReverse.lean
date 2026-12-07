import Audit.I143C684Optional

namespace Yulang.I143.C684.OptionalReverse
open C683 LayoutAudit LatticeAudit RepairAudit
open OptionalAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 320000
set_option cbv.maxSteps 16000000

theorem certificate : OptionalResume.check (actual reverse) = true := by cbv

theorem readback (out : Computation) (typed : Declarative (actual reverse) out) :
    ∃ a ∈ (OptionalResume.run (actual reverse)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  OptionalResume.readback _ certificate out typed

end Yulang.I143.C684.OptionalReverse

#print axioms Yulang.I143.C684.OptionalReverse.certificate
#print axioms Yulang.I143.C684.OptionalReverse.readback
