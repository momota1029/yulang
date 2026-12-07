import Audit.I143C684Open

namespace Yulang.I143.C684.OpenBoundary

open Yulang.I143.C682
open C682 C683 LayoutAudit UniversalAudit OpenAudit
open Yulang.I142.C677 (Declarative)

set_option maxHeartbeats 0
set_option maxRecDepth 280000
set_option cbv.maxSteps 17000000

theorem no_alternative : (OpenResume.run (actual observed)).alternatives.isEmpty = true := by cbv

theorem still_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => OpenResume.run) := by
  intro contract
  have valid : (actual observed).Admissible :=
    ⟨rfl,by simp [actual,Actual.input,observed,nest,Actual.decl]⟩
  have typed : Declarative (actual observed) (.top,Common.rowEmpty) := declarative_top observed
  obtain ⟨a,found,_,_,_⟩ := contract _ (actual observed) valid _ typed
  rw [List.isEmpty_iff.mp no_alternative] at found
  exact List.not_mem_nil found

end Yulang.I143.C684.OpenBoundary

#print axioms Yulang.I143.C684.OpenBoundary.no_alternative
#print axioms Yulang.I143.C684.OpenBoundary.still_not_complete
