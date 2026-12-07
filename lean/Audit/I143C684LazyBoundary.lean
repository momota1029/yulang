import Audit.I143C684Lazy

namespace Yulang.I143.C684.LazyBoundary

open Yulang.I143.C682
open C683 LayoutAudit LazyAudit

set_option maxHeartbeats 0
set_option maxRecDepth 280000
set_option cbv.maxSteps 17000000

theorem no_alternative : (LazyResume.run (actual needed)).alternatives.isEmpty = true := by cbv

theorem still_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => LazyResume.run) := by
  intro contract
  have valid := needed_admissible
  obtain ⟨a,found,_,_,_⟩ := contract _ (actual needed) valid _ needed_typed
  rw [List.isEmpty_iff.mp no_alternative] at found
  exact List.not_mem_nil found

end Yulang.I143.C684.LazyBoundary

#print axioms Yulang.I143.C684.LazyBoundary.no_alternative
#print axioms Yulang.I143.C684.LazyBoundary.still_not_complete
