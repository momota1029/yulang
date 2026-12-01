import Yulang.GeneralDeclarativeI65I74G07OriginalFrameExtraction516

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

def leafFrameWithUnusedTarget516 (n : Nat) : GeneralDeclarativeI65.AuthoredBodyFrame393 core509 child509 :=
  {leafFrame509 with placement := {leafFrame509.placement with targets := fun _ _ => n}}

def leafEventWithUnusedTarget516 (n : Nat) : Event problem509.old.state child509 :=
  ⟨leafFrameWithUnusedTarget516 n,leafHead509,fun i => Fin.elim0 i⟩

def sameSelectedLeafWithUnusedTarget516 (n : Nat) :
    SelectedEvent508 (p := problem509) (leafEventWithUnusedTarget516 n) :=
  ⟨leafTape509,⟨childSafe509,rfl,rfl⟩,⟨leafCandidate509,0,1,.here _ _,rfl,rfl⟩,
    rfl,rfl,⟨leafChecked509,fun _ _ => rfl⟩,childSafe509⟩

def originalTreeWithUnusedLeafTarget516 (n : Nat) : OriginalSelectedTree508 problem509 root509 fullDict509 :=
  .node parentEvent509 selectedParent509
    (.cons (.node (leafEventWithUnusedTarget516 n) (sameSelectedLeafWithUnusedTarget516 n) .nil) .nil)

theorem every_unused_leaf_target_variant_has_the_same_exact_where_and_literal_writes516 (n : Nat) :
    (leafEventWithUnusedTarget516 n).kids = [] ∧
    exactTreeWrites508 (originalTreeWithUnusedLeafTarget516 n) = selectedResult509.writes :=
  ⟨rfl,rfl⟩

def originalAnchorWithUnusedLeafTarget516 (n : Nat) :
    OriginalSelectedWriteAnchor515 ledger509 site509.key originalEndpoint509 originalEndpoint509
      actualUse509.key selectedResult509 :=
  ⟨rootSafe509,site509,actualUse509,fullDict509,originalTreeWithUnusedLeafTarget516 n,rfl,rfl,rfl,rfl,rfl,
    (every_unused_leaf_target_variant_has_the_same_exact_where_and_literal_writes516 n).2.symm,
    actual_residual_values_are_independently_backed509,
    actual_named_where_of_the_counterexample_is_independent509.1,
    actual_named_where_of_the_counterexample_is_independent509.2⟩


def leafPhysicalWithUnusedTarget516 (n : Nat) : PhysicalEvent509 problem509 :=
  ⟨child509,leafEventWithUnusedTarget516 n,sameSelectedLeafWithUnusedTarget516 n⟩

def physicalTargetOutsideTheLeaf516 (e : PhysicalEvent509 problem509) : Nat :=
  e.2.1.frame.placement.targets actualUse509.clause 0

theorem the_internal_leaf_frames_are_distinct_even_when_the_reports_are_identical516 (n m : Nat)
    (h : leafPhysicalWithUnusedTarget516 n = leafPhysicalWithUnusedTarget516 m) : n = m :=
  congrArg physicalTargetOutsideTheLeaf516 h

def maximumObservedNat516 : List Nat → Nat
  | [] => 0
  | a :: as => max a (maximumObservedNat516 as)

theorem every_finite_member_target_is_at_most_the_observed_maximum516 (ns : List Nat)
    (n : Nat) (hit : n ∈ ns) : n ≤ maximumObservedNat516 ns := by
  induction ns with
  | nil => contradiction
  | cons a rest ih =>
    rcases List.mem_cons.mp hit with rfl|seen
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih seen) (Nat.le_max_right _ _)

theorem in_every_finite_physical_event_table_an_independently_valid_tree_variant_is_unaddressed516
    (ls : List (PhysicalEvent509 problem509)) :
    ∃ n, ¬ OriginalTreeAddressed509 (readOriginalEventTable509 ls) (originalTreeWithUnusedLeafTarget516 n) := by
  let n := maximumObservedNat516 (ls.map physicalTargetOutsideTheLeaf516) + 1
  refine ⟨n,?_⟩
  intro addressed
  obtain ⟨slot,atSlot⟩ := addressed.2.1.1
  have h : ls[slot]? = some (leafPhysicalWithUnusedTarget516 n) :=
    (physical_event_table_replays_its_whole_same_request_and_no_other509 ls child509 slot _).mp atSlot
  have seen : leafPhysicalWithUnusedTarget516 n ∈ ls := List.mem_iff_getElem?.mpr ⟨slot,h⟩
  have bound := every_finite_member_target_is_at_most_the_observed_maximum516 (ls.map physicalTargetOutsideTheLeaf516)
    n (List.mem_map.mpr ⟨_,seen,rfl⟩)
  dsimp only [n] at bound
  omega

theorem the_fixed_two_frame_source_accepts_the_original_report_without_distinguishing_all_its_proofs516 :
    checkPostwriteFlat516 ledger509 (readEventFromActualFrameTable509 genuineFrameTable509)
      (.inr selectedReport509) (.inr finalWire509) = true ∧
    AllFitAtOriginalWriteEpoch515 problem509 ledger509 selectedReport509 := by
  have ran : checkPostwriteFlat516 ledger509 (readEventFromActualFrameTable509 genuineFrameTable509)
      (.inr selectedReport509) (.inr finalWire509) = true := by
    have raw : rawRootBit508 problem509 = false := by decide +kernel
    simpa only [selectedReport509,checkPostwriteFlat516,raw,Bool.false_eq_true,↓reduceIte] using
      old_nat_packet_can_propose_writes_from_exact_frames_without_preloaded_event_outputs509
  exact ⟨ran,(every_accepted_postwrite_wire_is_original_and_meaningful_at_its_fixed_epoch516
    ledger509 (readEventFromActualFrameTable509 genuineFrameTable509) selectedReport509 finalWire509 ran).2⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
