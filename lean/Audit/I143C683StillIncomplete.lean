import Audit.I143C683Layouts

namespace Yulang.I143.C683.StillIncomplete

open Yulang.I143.C682
open LayoutAudit

set_option maxHeartbeats 0
set_option maxRecDepth 280000
set_option cbv.maxSteps 6500000

theorem no_alternative : (LayoutResume.resume (actual crossing)).alternatives.isEmpty = true := by cbv

theorem still_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => LayoutResume.resume) := by
  intro contract
  have valid : (actual crossing).Admissible :=
    ⟨rfl,by simp [actual,Actual.input,crossing,nest,Actual.decl]⟩
  obtain ⟨a,found,_,_,_⟩ := contract _ (actual crossing) valid _ (declarative_top crossing)
  rw [List.isEmpty_iff.mp no_alternative] at found
  exact List.not_mem_nil found

end Yulang.I143.C683.StillIncomplete

#print axioms Yulang.I143.C683.StillIncomplete.no_alternative
#print axioms Yulang.I143.C683.StillIncomplete.still_not_complete
