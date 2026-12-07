import Yulang.I143ClosedResume683
import Audit.I143C682DefaultControls

namespace Yulang.I143.C683.SameLabelAudit

open Yulang.I143.C682
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.Core.PresenceGeneration (Comp)

#guard (DefaultResume.resume DefaultAudit.sameInput).residual.isSome
#guard ClosedResume.check DefaultAudit.sameInput
#guard (ClosedResume.resume DefaultAudit.sameInput).alternatives.length == 1
#guard !(ClosedResume.resume DefaultAudit.sameInput).residual.isSome

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 2000000 in
theorem certificate : ClosedResume.check DefaultAudit.sameInput = true := by cbv

theorem covers (out : Computation) (typed : Declarative DefaultAudit.sameInput out) :
    ∃ a ∈ (ClosedResume.resume DefaultAudit.sameInput).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  ClosedResume.readback _ certificate out typed

theorem least_represented : ∃ a ∈ (ClosedResume.resume DefaultAudit.sameInput).alternatives,
    ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) (Actual.templateLeast 31 ControlAudit.sameShape) :=
  covers _ ((ControlAudit.same_label_least _).mpr (C679.LetEta.comp_refl _))

end Yulang.I143.C683.SameLabelAudit

#print axioms Yulang.I143.C683.SameLabelAudit.certificate
#print axioms Yulang.I143.C683.SameLabelAudit.covers
#print axioms Yulang.I143.C683.SameLabelAudit.least_represented
