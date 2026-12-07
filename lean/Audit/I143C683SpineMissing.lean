import Audit.I143C683SpineShape

namespace Yulang.I143.C683.SpineMissingKernel

open SpineAudit (actual missingPayload expected exact_least)
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 2400000 in
theorem certificate : SpineResume.check (actual missingPayload) = true := by cbv

theorem covers (out : Computation) (typed : Declarative (actual missingPayload) out) :
    ∃ a ∈ (SpineResume.resume (actual missingPayload)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  SpineResume.readback _ certificate out typed

theorem exact_return (out : Computation) :
    (∃ a ∈ (SpineResume.resume (actual missingPayload)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out) ↔
      Yulang.Core.PresenceGeneration.Comp.le Common.model (expected missingPayload) out := by
  constructor
  · rintro ⟨a,inList,rows,vals,eq⟩
    have allowed : (actual missingPayload).Admissible :=
      ⟨rfl, by decide⟩
    have below := (exact_least missingPayload _).mp (SpineResume.sound _ allowed a inList rows vals)
    exact ⟨Common.subtype_trans below.1 eq.1.1,Common.rowLe_trans below.2 eq.2.1⟩
  · intro h
    exact covers out ((exact_least missingPayload _).mpr h)

end Yulang.I143.C683.SpineMissingKernel

#print axioms Yulang.I143.C683.SpineMissingKernel.certificate
#print axioms Yulang.I143.C683.SpineMissingKernel.covers
#print axioms Yulang.I143.C683.SpineMissingKernel.exact_return
