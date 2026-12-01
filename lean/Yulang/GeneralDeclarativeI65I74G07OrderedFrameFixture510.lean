import Yulang.GeneralDeclarativeI65I74G07OrderedFrameFromTape510
import Yulang.GeneralDeclarativeI65I74G07ReplayOriginalFrames509

set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

theorem visibleParentChecked510 : CheckedVisible510 core509 root509 := by
  intro row seen
  have q : row = parent509 := List.mem_singleton.mp seen
  cases q
  exact parentChecked509

theorem visibleLeafChecked510 : CheckedVisible510 core509 child509 := by
  intro row seen
  have q : row = leaf509 := List.mem_singleton.mp seen
  cases q
  exact leafChecked509

def orderedParentFrame510 : Option (OriginalSelectedFrame509 problem509 root509) :=
  buildOrderedFrameFromTape510 parentTape509 parentFrame509.placement visibleParentChecked510

def orderedLeafFrame510 : Option (OriginalSelectedFrame509 problem509 child509) :=
  buildOrderedFrameFromTape510 leafTape509 leafFrame509.placement visibleLeafChecked510

theorem actual_parent_frame_is_constructed_from_the_whole_tape510 :
    orderedParentFrame510 = some preparedParentFrame509 := by rfl

theorem actual_leaf_frame_reads_raw_ordinal_one_not_filtered_zero510 :
    orderedLeafFrame510 = some preparedLeafFrame509 ∧ preparedLeafFrame509.frame.ordinal = 1 :=
  ⟨rfl,rfl⟩

def scanBuiltFrameTable510 : Option (List (PhysicalOriginalFrame509 problem509)) := do
  let r ← orderedParentFrame510
  let c ← orderedLeafFrame510
  pure [⟨root509,r⟩,⟨child509,c⟩]

def scanBuiltEvents510 : ReadActualEvents509 problem509 := fun q i =>
  scanBuiltFrameTable510.bind (fun rows => readEventFromActualFrameTable509 rows q i)

theorem actual_old_packet_passes_with_no_prebuilt_source_frames_or_outputs510 :
    (proposeFlatWrites509 ledger509 scanBuiltEvents510 site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 finalWire509).isSome = true := by
  have same : scanBuiltEvents510 = readEventFromActualFrameTable509 genuineFrameTable509 := rfl
  rw [same]
  exact old_nat_packet_can_propose_writes_from_exact_frames_without_preloaded_event_outputs509

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
