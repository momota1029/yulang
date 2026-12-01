import Yulang.GeneralDeclarativeI65I74G18C438Bridge532
import Yulang.GeneralDeclarativeI65I74G17CompletedControls531

set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open Yulang.G17CompletedFixture531
open ExactUnfinished531 (actualCompleted531)

noncomputable def actualPort532 := c438Port532 actualCompleted531
noncomputable def actualCurrent532 : ReleaseRecord532 := actualPort532.record 2
noncomputable def staleCurrent532 : ReleaseRecord532 := actualPort532.record 1
noncomputable def displacedOutput532 : ReleaseRecord532 :=
  {actualCurrent532 with port := {actualCurrent532.port with
    output := {actualCurrent532.port.output with occurrence := [102]}}}
noncomputable def displacedReceiver532 : ReleaseRecord532 :=
  {actualCurrent532 with port := {actualCurrent532.port with address := {actualCurrent532.port.address with
    receiver := {actualCurrent532.port.address.receiver with occurrence := [203]}}}}
noncomputable def wrongTypedPosition532 : ReleaseRecord532 :=
  {actualCurrent532 with port := {actualCurrent532.port with address :=
    {actualCurrent532.port.address with physicalRow := 1}}}

theorem C438_positive_trace_and_receipt_read_back_original_addresses532 :
    actualCurrent532.port.address.receiver.occurrence = [202] ∧
    actualCurrent532.port.address.receiver.lower = 40 ∧
    actualCurrent532.port.address.receiverUpper = 42 ∧
    actualCurrent532.port.address.rootOccurrence = [101] ∧
    actualCurrent532.port.output.occurrence = [101] ∧
    actualCurrent532.port.output.declarationOrdinal = 0 ∧
    actualCurrent532.port.output.outputOrdinal = 0 ∧
    actualCurrent532.port.address.physicalRow = 0 := by
  decide +kernel

theorem original_C438_positive_and_retained_but_not_released_control532 :
    CompletedEntry438.check problem desired (.completedLower wire) = true ∧
    readOriginalPort532 actualPort532 2 [actualCurrent532] actualCurrent532 = .reopened ∧
    readOriginalPort532 actualPort532 2 [] actualCurrent532 ≠ .reopened := by
  exact ⟨public_entry_accepts_original_completed_lower438,
    original_C438_root_can_be_reused_only_with_a_separately_supplied_current_grant532 actualCompleted531 2⟩

theorem C438_equal_payload_does_not_authorize_stale_and_displaced_ports532 :
    staleCurrent532.epoch.retained = actualCurrent532.epoch.retained ∧
    displacedOutput532.port.output.typedRhs = actualCurrent532.port.output.typedRhs ∧
    displacedOutput532.port.output.target = actualCurrent532.port.output.target ∧
    displacedReceiver532.port.output = actualCurrent532.port.output ∧
    wrongTypedPosition532.port.output = actualCurrent532.port.output ∧
    readOriginalPort532 actualPort532 2 [staleCurrent532] actualCurrent532 ≠ .reopened ∧
    readOriginalPort532 actualPort532 2 [actualCurrent532] staleCurrent532 ≠ .reopened ∧
    readOriginalPort532 actualPort532 2 [actualCurrent532] displacedOutput532 ≠ .reopened ∧
    readOriginalPort532 actualPort532 2 [actualCurrent532] displacedReceiver532 ≠ .reopened ∧
    readOriginalPort532 actualPort532 2 [wrongTypedPosition532] actualCurrent532 ≠ .reopened := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  all_goals
    intro h
    rw [readOriginalPort532,read_released_exactly_with_original_receipt_and_current_grant532] at h
  · have impossible := congrArg (·.epoch.revision) (List.mem_singleton.mp h.2.2)
    cases impossible
  · have impossible := congrArg (fun o : Option ReleaseRecord532 => o.map (·.epoch.revision)) h.2.1
    cases impossible
  · have impossible := congrArg (fun o : Option ReleaseRecord532 => o.map (·.port.output.occurrence)) h.2.1
    have earlier : actualCurrent532.port.output.occurrence = [101] :=
      C438_positive_trace_and_receipt_read_back_original_addresses532.2.2.2.2.1
    change some actualCurrent532.port.output.occurrence = some [102] at impossible
    rw [earlier] at impossible
    cases impossible
  · have impossible := congrArg
      (fun o : Option ReleaseRecord532 => o.map (·.port.address.receiver.occurrence)) h.2.1
    change some actualCurrent532.port.address.receiver.occurrence = some [203] at impossible
    rw [C438_positive_trace_and_receipt_read_back_original_addresses532.1] at impossible
    cases impossible
  · have impossible := congrArg (·.port.address.physicalRow) (List.mem_singleton.mp h.2.2)
    change actualCurrent532.port.address.physicalRow = 1 at impossible
    rw [C438_positive_trace_and_receipt_read_back_original_addresses532.2.2.2.2.2.2.2] at impossible
    cases impossible

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
