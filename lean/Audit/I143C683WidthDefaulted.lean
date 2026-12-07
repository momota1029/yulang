import Audit.I143C683WidthShape

namespace Yulang.I143.C683.WidthDefaultedAudit

open SpineAudit (actual expected exact_least)
open WidthAudit (defaulted)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

set_option maxHeartbeats 0 in
set_option maxRecDepth 260000 in
set_option cbv.maxSteps 3000000 in
theorem certificate : WidthResume.check (actual defaulted) = true := by cbv

theorem all_actual (out : Computation) (typed : Declarative (actual defaulted) out) :
    ∃ a ∈ (WidthResume.resume (actual defaulted)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  WidthResume.readback _ certificate out typed

theorem least_present :
    ∃ a ∈ (WidthResume.resume (actual defaulted)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) (expected defaulted) :=
  all_actual _ ((exact_least defaulted _).mpr (Yulang.I143.C679.LetEta.comp_refl _))

end Yulang.I143.C683.WidthDefaultedAudit

#print axioms Yulang.I143.C683.WidthDefaultedAudit.certificate
#print axioms Yulang.I143.C683.WidthDefaultedAudit.all_actual
#print axioms Yulang.I143.C683.WidthDefaultedAudit.least_present
