import Audit.I143C683Layouts

namespace Yulang.I143.C683.LayoutPermute
open LayoutAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option cbv.maxSteps 10000000

theorem certificate : LayoutResume.check (actual permute) = true := by cbv

theorem covers (out : Computation) (typed : Declarative (actual permute) out) :
    ∃ a ∈ (LayoutResume.resume (actual permute)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  LayoutResume.readback _ certificate out typed

end Yulang.I143.C683.LayoutPermute

#print axioms Yulang.I143.C683.LayoutPermute.certificate
#print axioms Yulang.I143.C683.LayoutPermute.covers
