import Audit.I143C682Default

namespace Yulang.I143.C682.DefaultKernel

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.Core.PresenceGeneration (Comp)

set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option cbv.maxSteps 1800000

open NestedAudit (dayBoundary)

theorem certificate : DefaultResume.check dayBoundary = true := by cbv

theorem covers (out : Computation) :
    (∃ a ∈ (DefaultResume.resume dayBoundary).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters), Common.CompEquivalent (a.instantiate rows values) out) ↔
      Comp.le Common.model ModularAudit.expected out := by
  constructor
  · rintro ⟨a,m,rows,values,equiv⟩
    have valid : dayBoundary.Admissible := ⟨rfl,by simp [dayBoundary,Actual.input,NestedAudit.defaultResponse,Actual.decl]⟩
    have typed := DefaultResume.sound dayBoundary valid a m rows values
    have minimum := (ModularAudit.boundary_exact _).mp typed
    exact ⟨Common.subtype_trans minimum.1 equiv.1.1,Common.rowLe_trans minimum.2 equiv.2.1⟩
  · intro le
    exact DefaultResume.readback _ certificate out ((ModularAudit.boundary_exact out).mpr le)

end Yulang.I143.C682.DefaultKernel

#print axioms Yulang.I143.C682.DefaultKernel.certificate
#print axioms Yulang.I143.C682.DefaultKernel.covers
