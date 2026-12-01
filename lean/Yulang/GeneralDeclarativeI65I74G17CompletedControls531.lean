import Yulang.GeneralDeclarativeI65I74G17CompletedPort531
import Yulang.GeneralDeclarativeI65I74G17CompletedFixture531

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open Yulang.G17CompletedFixture531
open CompletedEntry438 (Replay438 replay438)
open Checker408 (Problem)

def actualCompleted531 : Replay438 logicalState query wire :=
  (replay438 logicalState query wire).get (by decide +kernel)

def completedTape531 := exactPriorPortTape531 actualCompleted531

theorem completed_control_is_not_faked_by_an_authored_lower_or_known_value531 :
    CompletedEntry438.check problem desired (.completedLower wire) = true ∧
    rawPending531 logicalState query completedTape531.table 0 = .reopenHead ∧
    (completedTape531.cells[1]?.map (·.site.lower)) = some 40 ∧
    (completedTape531.cells[1]?.map (·.site.occurrence)) = some [101] ∧
    ¬ ∃ o ∈ core.origins, o.slot = 40 := by
  refine ⟨public_entry_accepts_original_completed_lower438,
    (actual_public_completed_port_reopens_old_head_without_issuing_any_release531 actualCompleted531).1,
    by decide +kernel,by decide +kernel,?_⟩
  simp [core,opened]

def counterfeitedCompletedSite531 : PhysicalSite531 := ⟨[102],11,.emitted,0,40⟩

theorem same_target_and_same_nominal_constructor_at_wrong_port_cannot_reopen531 :
    ¬ Nonempty (CompletedHeadReceipt531 PriorSource406 (liftState logicalState)
      (priorPortAuthority531 actualCompleted531) counterfeitedCompletedSite531) ∧
    CompletedEntry438.check problem desired (.completedLower {wire with seedRetainedRow := 1}) = false := by
  refine ⟨exact_old_port_address_cannot_move_to_another_occurrence_with_the_same_target531
    actualCompleted531 (by decide +kernel),?_⟩
  decide +kernel

def replacedCompletedTape531 : SupportWire531 :=
  ⟨completedTape531.cells.set 1 ⟨counterfeitedCompletedSite531,.completed⟩,completedTape531.edges⟩

theorem forged_authorized_label_does_not_pass_the_exact_old_port_report531 :
    checkScopedReport531 logicalState query completedTape531 0
      {exactReport531 logicalState query completedTape531 0 with tape := replacedCompletedTape531} = false := by
  apply different_original_cell_tape_cannot_become_a_pending_report531
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
