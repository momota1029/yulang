import Audit.I143C679NestedActual

namespace Yulang.I143.C679.NestedActual
open Yulang.I141.C675 (Outcome)

private theorem no_retry : Combined.resume source = MultiRigidTrial.resume source := by
  unfold Combined.resume
  change LetEtaTrial.resume source = MultiRigidTrial.resume source
  unfold LetEtaTrial.resume
  cases MultiRigidTrial.resume source <;> rfl

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 11000000 in
theorem kernel_empty : (Combined.resume source).alternatives.isEmpty = true := by
  rw [no_retry]
  cbv

theorem combined_counterexample :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => Combined.resume) := by
  intro all
  have ok : source.Admissible := ⟨rfl,by simp [source]⟩
  obtain ⟨a,member,_,_,_⟩ := all _ source ok _ source_typed
  rw [List.isEmpty_iff.mp kernel_empty] at member
  exact List.not_mem_nil member

end Yulang.I143.C679.NestedActual

#print axioms Yulang.I143.C679.NestedActual.kernel_empty
#print axioms Yulang.I143.C679.NestedActual.combined_counterexample
