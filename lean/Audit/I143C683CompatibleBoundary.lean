import Audit.I143C683Compatible

namespace Yulang.I143.C683.CompatibleBoundary

open Yulang.I143.C682
open LayoutAudit LatticeAudit

set_option maxHeartbeats 0
set_option maxRecDepth 280000
set_option cbv.maxSteps 6500000

theorem no_alternative : (CompatibleResume.resume (actual closedMismatch)).alternatives.isEmpty = true := by cbv

theorem still_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => CompatibleResume.resume) := by
  intro contract
  have valid := admissible_closedMismatch
  obtain ⟨a,found,_,_,_⟩ := contract _ (actual closedMismatch) valid _ (declarative_top closedMismatch)
  rw [List.isEmpty_iff.mp no_alternative] at found
  exact List.not_mem_nil found

end Yulang.I143.C683.CompatibleBoundary

#print axioms Yulang.I143.C683.CompatibleBoundary.no_alternative
#print axioms Yulang.I143.C683.CompatibleBoundary.still_not_complete
