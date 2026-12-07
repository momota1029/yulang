import Audit.I143C683Layouts

namespace Yulang.I143.C683.LayoutWidth
open LayoutAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option cbv.maxSteps 10000000

theorem certificate : LayoutResume.check (actual switchWidth) = true := by cbv

theorem covers (out : Computation) (typed : Declarative (actual switchWidth) out) :
    ∃ a ∈ (LayoutResume.resume (actual switchWidth)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  LayoutResume.readback _ certificate out typed

end Yulang.I143.C683.LayoutWidth

#print axioms Yulang.I143.C683.LayoutWidth.certificate
#print axioms Yulang.I143.C683.LayoutWidth.covers
