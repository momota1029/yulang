import Yulang.I143ClosedResume683
import Audit.I143C682ProductDefault

namespace Yulang.I143.C683.ProductAudit

open Yulang.I143.C682
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.Core.PresenceGeneration (Comp)

#guard (DefaultResume.resume ProductDefault.actual).residual.isSome
#guard ClosedResume.check ProductDefault.actual
#guard (ClosedResume.resume ProductDefault.actual).alternatives.length == 1
#guard !(ClosedResume.resume ProductDefault.actual).residual.isSome

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 2000000 in
theorem certificate : ClosedResume.check ProductDefault.actual = true := by cbv

theorem covers (out : Computation) (typed : Declarative ProductDefault.actual out) :
    ∃ a ∈ (ClosedResume.resume ProductDefault.actual).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  ClosedResume.readback _ certificate out typed

theorem least_represented : ∃ a ∈ (ClosedResume.resume ProductDefault.actual).alternatives,
    ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) (ProductDefault.expected) :=
  covers _ ((ProductDefault.exact_least _).mpr (C679.LetEta.comp_refl _))

end Yulang.I143.C683.ProductAudit

#print axioms Yulang.I143.C683.ProductAudit.certificate
#print axioms Yulang.I143.C683.ProductAudit.covers
#print axioms Yulang.I143.C683.ProductAudit.least_represented
