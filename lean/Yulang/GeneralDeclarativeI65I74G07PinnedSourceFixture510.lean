import Yulang.GeneralDeclarativeI65I74G07PinnedSourceEvents510
import Yulang.GeneralDeclarativeI65I74G07SourceInputFixture510

set_option maxHeartbeats 30000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

def parentBinders510 : BindingRow510 := ⟨root509,0,0,[(7,⟨51,51,51⟩),(8,⟨52,52,52⟩),(9,⟨21,21,21⟩)]⟩
def leafBinders510 : BindingRow510 := ⟨child509,0,1,[(10,⟨21,21,21⟩)]⟩

def pinnedParent510 : PinnedFrameInputs510 problem509 root509 :=
  ⟨parentSourceInput510,[some parentBinders510]⟩
def pinnedLeaf510 : PinnedFrameInputs510 problem509 child509 :=
  ⟨leafSourceInput510,[some leafBinders510]⟩

def exactPinnedSources510 : List (PhysicalPinnedSource510 problem509) :=
  [⟨root509,pinnedParent510⟩,⟨child509,pinnedLeaf510⟩]

theorem the_named_source_frame_reuses_each_actual_residual_coordinate510 :
    (buildFrameFromPinnedSource510 pinnedParent510).map (fun f =>
      let c := f.frame.names.input 9; (c.lower,c.center,c.upper)) = some (21,21,21) := by
  decide +kernel

theorem pinned_read_does_not_accept_retitling_the_source_request_or_raw_index510 :
    (readOriginalBindingRow510 root509 0 1 parent509 parentBinders510).isSome = false ∧
      (readOriginalBindingRow510 child509 0 0 parent509 parentBinders510).isSome = false := by
  decide +kernel

theorem pinned_read_refuses_duplicate_or_missing_inputs510 :
    (readOriginalBindingRow510 root509 0 0 parent509
      {parentBinders510 with values := (9,⟨21,21,21⟩) :: parentBinders510.values}).isSome = false ∧
    (readOriginalBindingRow510 root509 0 0 parent509
      {parentBinders510 with values := [(7,⟨51,51,51⟩),(8,⟨52,52,52⟩)]}).isSome = false := by
  decide +kernel

theorem a_missing_pinned_table_never_reguesses_the_positive_original_capture510 :
    (buildFrameFromPinnedSource510 {pinnedParent510 with bindings := []}).isSome = false := by
  decide +kernel

theorem old_prewrite_packet_passes_from_pinned_binding_tables_without_tapes_frames_or_emitted_outputs510 :
    (proposeFlatWrites509 ledger509 (readEventsFromPinnedInputs510 exactPinnedSources510) site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 finalWire509).isSome = true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
