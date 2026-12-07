import Audit.I143C683Repair

namespace Yulang.I143.C683.RepairRightExtra
open LayoutAudit RepairAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option cbv.maxSteps 10000000

theorem certificate : RepairResume.check (actual rightExtra) = true := by cbv

theorem covers (out : Computation) (typed : Declarative (actual rightExtra) out) :
    ∃ a ∈ (RepairResume.run (actual rightExtra)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  RepairResume.readback _ certificate out typed

end Yulang.I143.C683.RepairRightExtra

#print axioms Yulang.I143.C683.RepairRightExtra.certificate
#print axioms Yulang.I143.C683.RepairRightExtra.covers
