import Yulang.I144InheritedReturnedC695
import Yulang.I144ActualResumeControlsC695

namespace Yulang.I144.C695.CoverageCriterion
open C690.Fragment (Program F)
open C690.Interface (Admissible)
open Yulang.I143.C687
open C695.Controls (earlyReturned)

set_option cbv.maxSteps 400000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9000 in
theorem checked_original_relay : DeferredReceipt.checked earlyReturned = true := by cbv

theorem checked_relay_is_actual_and_exact :
    ∃ xs, legacy (Program.ground (n := 1) earlyReturned) = .returned xs ∧
      run (Program.ground (n := 1) earlyReturned) = .kept (.returned xs) ∧
      Listed (run (Program.ground (n := 1) earlyReturned)) := by
  have ad : Admissible (Program.ground (n := 1) earlyReturned) :=
    of_decide_eq_true (inst := C690.EntryPoint.admitted _) (by decide)
  exact inherited_actual_of_checked_positive earlyReturned ad
    C693.GroundSchema.Plus.Controls.mutated_is_in_F checked_original_relay
    ⟨_,C693.GroundSchema.Plus.Controls.mutation_typed ()⟩

end Yulang.I144.C695.CoverageCriterion
