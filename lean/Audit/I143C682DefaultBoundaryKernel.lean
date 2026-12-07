import Audit.I143C682Default

namespace Yulang.I143.C682.DefaultBoundaryKernel

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.Core.PresenceGeneration (Comp)

set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option cbv.maxSteps 1800000

open DefaultAudit (nextBoundary)

theorem no_alternative : (DefaultResume.resume nextBoundary).alternatives.isEmpty = true := by cbv

theorem still_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => DefaultResume.resume) := by
  intro contract
  have valid : nextBoundary.Admissible :=
    ⟨rfl,by simp [nextBoundary,Actual.input,DefaultAudit.exactEmptyResponse,DefaultAudit.nest,Actual.decl]⟩
  obtain ⟨a,found,_,_,_⟩ := contract _ nextBoundary valid _ DefaultAudit.exactEmpty_typed
  rw [List.isEmpty_iff.mp no_alternative] at found
  exact List.not_mem_nil found

end Yulang.I143.C682.DefaultBoundaryKernel

#print axioms Yulang.I143.C682.DefaultBoundaryKernel.no_alternative
#print axioms Yulang.I143.C682.DefaultBoundaryKernel.still_not_complete
