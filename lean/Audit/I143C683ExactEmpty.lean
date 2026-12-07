import Yulang.I143ClosedResume683
import Audit.I143C682Closed

namespace Yulang.I143.C683.ExactEmptyAudit

open Yulang.I143.C682
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.Core.PresenceGeneration (Comp)

#guard (DefaultResume.resume DefaultAudit.nextBoundary).residual.isSome
#guard ClosedResume.check DefaultAudit.nextBoundary
#guard (ClosedResume.resume DefaultAudit.nextBoundary).alternatives.length == 1
#guard !(ClosedResume.resume DefaultAudit.nextBoundary).residual.isSome

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 2000000 in
theorem certificate : ClosedResume.check DefaultAudit.nextBoundary = true := by cbv

theorem covers (out : Computation) (typed : Declarative DefaultAudit.nextBoundary out) :
    ∃ a ∈ (ClosedResume.resume DefaultAudit.nextBoundary).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  ClosedResume.readback _ certificate out typed

theorem least_represented : ∃ a ∈ (ClosedResume.resume DefaultAudit.nextBoundary).alternatives,
    ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) (ClosedAudit.expected) :=
  covers _ ((ClosedAudit.exact_frontier _).mpr (C679.LetEta.comp_refl _))

end Yulang.I143.C683.ExactEmptyAudit

#print axioms Yulang.I143.C683.ExactEmptyAudit.certificate
#print axioms Yulang.I143.C683.ExactEmptyAudit.covers
#print axioms Yulang.I143.C683.ExactEmptyAudit.least_represented
