import Yulang.I143AlignedResume683
import Audit.I143C683WidthShape

namespace Yulang.I143.C683.AlignedAudit

open Yulang.I143.C682
open Yulang.I142.C677 (Input Declarative)
open CommonEffectRequestGeneration (Computation)
open Yulang.Core.PresenceGeneration (Comp)
open SpineAudit (actual expected)
open C680.FreeAxisFamily (ar localTy)

def payloadCode : Actual.Response := .recordDefault 8 WidthAudit.latticeSource (localTy 0)
def parsed := AlignedParser.parse payloadCode
theorem parses : parsed.isSome = true := by cbv
def payload := parsed.get parses

theorem same_subject : actual payload.val = WidthAudit.latticeInput := by
  change Actual.input 31
    (ar (ar (ar (localTy 0) (localTy 0)) (localTy 0)) payload.val.term) = _
  rw [payload.property]
  rfl

theorem exact_least (out : Computation) :
    Declarative WidthAudit.latticeInput out ↔ Comp.le Common.model (expected payload.val) out := by
  rw [← same_subject]
  exact SpineAudit.exact_least _ _

#guard AlignedResume.check WidthAudit.latticeInput
#guard (AlignedResume.resume WidthAudit.latticeInput).alternatives.length == 1
#guard !(AlignedResume.resume WidthAudit.latticeInput).residual.isSome

set_option maxHeartbeats 0 in
set_option maxRecDepth 280000 in
set_option cbv.maxSteps 3000000 in
theorem certificate : AlignedResume.check WidthAudit.latticeInput = true := by cbv

theorem covers (out : Computation) (typed : Declarative WidthAudit.latticeInput out) :
    ∃ a ∈ (AlignedResume.resume WidthAudit.latticeInput).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  AlignedResume.readback _ certificate out typed

end Yulang.I143.C683.AlignedAudit

#print axioms Yulang.I143.C683.LatticeDefault.record_union
#print axioms Yulang.I143.C683.LatticeDefault.default_union
#print axioms Yulang.I143.C683.LatticeDefault.intersection_not_exact
#print axioms Yulang.I143.C683.AlignedUnion.leafFamily
#print axioms Yulang.I143.C683.AlignedUnion.rows
#print axioms Yulang.I143.C683.AlignedUnion.merge
#print axioms Yulang.I143.C683.AlignedAudit.parses
#print axioms Yulang.I143.C683.AlignedAudit.same_subject
#print axioms Yulang.I143.C683.AlignedAudit.exact_least
#print axioms Yulang.I143.C683.AlignedAudit.certificate
#print axioms Yulang.I143.C683.AlignedAudit.covers
