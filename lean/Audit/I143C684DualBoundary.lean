import Audit.I143C684Dual

namespace Yulang.I143.C684.DualBoundary

open Yulang.I143.C682
open C683 LayoutAudit UniversalAudit

set_option maxHeartbeats 0
set_option maxRecDepth 280000
set_option cbv.maxSteps 17000000

theorem no_alternative : (DualResume.run (actual unstable)).alternatives.isEmpty = true := by cbv

theorem still_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => DualResume.run) := by
  intro contract
  have valid := unstable_admissible
  obtain ⟨a,found,_,_,_⟩ := contract _ (actual unstable) valid _ unstable_typed
  rw [List.isEmpty_iff.mp no_alternative] at found
  exact List.not_mem_nil found

end Yulang.I143.C684.DualBoundary

#print axioms Yulang.I143.C684.DualBoundary.no_alternative
#print axioms Yulang.I143.C684.DualBoundary.still_not_complete
