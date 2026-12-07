import Audit.I143C684Directional

namespace Yulang.I143.C684.DirectionalBoundary

open Yulang.I143.C682
open C683 LayoutAudit DirectionalAudit

set_option maxHeartbeats 0
set_option maxRecDepth 280000
set_option cbv.maxSteps 17000000

theorem no_alternative : (DirectionalResume.run (actual conflicted)).alternatives.isEmpty = true := by cbv

theorem still_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => DirectionalResume.run) := by
  intro contract
  have valid := remaining_admissible
  obtain ⟨a,found,_,_,_⟩ := contract _ (actual conflicted) valid _ remaining_typed
  rw [List.isEmpty_iff.mp no_alternative] at found
  exact List.not_mem_nil found

end Yulang.I143.C684.DirectionalBoundary

#print axioms Yulang.I143.C684.DirectionalBoundary.no_alternative
#print axioms Yulang.I143.C684.DirectionalBoundary.still_not_complete
