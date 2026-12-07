import Audit.I143C683Repair

namespace Yulang.I143.C683.RepairLeftExtra
open LayoutAudit RepairAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option cbv.maxSteps 10000000

theorem certificate : RepairResume.check (actual leftExtra) = true := by cbv

theorem covers (out : Computation) (typed : Declarative (actual leftExtra) out) :
    ∃ a ∈ (RepairResume.run (actual leftExtra)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  RepairResume.readback _ certificate out typed

end Yulang.I143.C683.RepairLeftExtra

#print axioms Yulang.I143.C683.RepairLeftExtra.certificate
#print axioms Yulang.I143.C683.RepairLeftExtra.covers
