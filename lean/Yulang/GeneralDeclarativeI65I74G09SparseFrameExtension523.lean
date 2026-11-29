import Yulang.GeneralDeclarativeI65I74G09SparseFrameEntry523

set_option maxHeartbeats 55000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
open SourceSupport502 (SourceLedger502)
open WholeMerge517 (gateOpenRoster519)
open CandidateTape485 (visible485 CandidateVisitKey485 G05SignedReceipt489)
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

theorem adding_an_unrelated_original_frame_prefix_keeps_successful_source_reads_at_their_new_literal_indices523
    {p : FullProblem} (earlier old : List (PhysicalOriginalFrame509 p))
    {q : I72.Request} {i : Nat} {e : ActualEventCell509 p q}
    (now : readEventFromActualFrameTable509 old q i = some e) :
    readEventFromActualFrameTable509 (earlier ++ old) q (earlier.length+i) = some e := by
  obtain ⟨f,atIndex,exact⟩ := (actual_frame_table_never_accepts_an_unplaced_event509 ..).mp now
  apply (actual_frame_table_never_accepts_an_unplaced_event509 ..).mpr
  refine ⟨f,?_,exact⟩
  rw [List.getElem?_append_right (by omega)]
  have offset : earlier.length + i - earlier.length = i := by omega
  rwa [offset]

mutual
theorem a_prefix_preserves_every_old_independently_addressed_sibling_tree523
    {p : FullProblem} (earlier old : List (PhysicalOriginalFrame509 p)) {q d}
    (t : OriginalSelectedTree508 p q d)
    (was : OriginalTreeAddressed509 (readEventFromActualFrameTable509 old) t) :
    OriginalTreeAddressed509 (readEventFromActualFrameTable509 (earlier ++ old)) t := by
  cases t with
  | node e t forest =>
    obtain ⟨⟨i,atSlot⟩,rest⟩ := was
    exact ⟨⟨earlier.length+i,
      adding_an_unrelated_original_frame_prefix_keeps_successful_source_reads_at_their_new_literal_indices523
        earlier old atSlot⟩,
      a_prefix_preserves_every_old_independently_addressed_sibling_forest523 earlier old forest rest⟩

theorem a_prefix_preserves_every_old_independently_addressed_sibling_forest523
    {p : FullProblem} (earlier old : List (PhysicalOriginalFrame509 p)) {qs ds}
    (f : OriginalSelectedForest508 p qs ds)
    (was : OriginalForestAddressed509 (readEventFromActualFrameTable509 old) f) :
    OriginalForestAddressed509 (readEventFromActualFrameTable509 (earlier ++ old)) f := by
  cases f with
  | nil => trivial
  | cons first rest =>
    exact ⟨a_prefix_preserves_every_old_independently_addressed_sibling_tree523 earlier old first was.1,
      a_prefix_preserves_every_old_independently_addressed_sibling_forest523 earlier old rest was.2⟩
end

theorem unrelated_prefix_frames_do_not_change_the_exact_authored_sibling_write_batch523
    {p : FullProblem} (extra frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request)
    (ownerSlot whereIdx : Nat) (rows : List (RetainedEquation p.state.base))
    (h : OriginalG09SiblingRows523 (readEventFromActualFrameTable509 frames) owner ownerSlot whereIdx rows) :
    OriginalG09SiblingRows523 (readEventFromActualFrameTable509 (extra ++ frames))
      owner (extra.length + ownerSlot) whereIdx rows := by
  obtain ⟨e,original,focal,ds,forest,reads,sameRows⟩ := h
  exact ⟨e,adding_an_unrelated_original_frame_prefix_keeps_successful_source_reads_at_their_new_literal_indices523
    extra frames original,focal,ds,forest,
    a_prefix_preserves_every_old_independently_addressed_sibling_forest523 extra frames forest reads,sameRows⟩

/-- An independently nominated added earlier need not have any B6
data of its own. The original snapshot, roster and signed priority
are kept fixed, and all keys are still independently distinct. -/
theorem unrelated_unread_frames_need_not_block_an_existing_exact_g09_diagnostic523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (extra frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request)
    (ownerSlot whereIdx : Nat) (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result)
    (distinct : checkDistinctG09OriginalFrames523 (extra ++ frames) = true)
    (accepts : checkG09FromSparseSiblingFrames523 frames owner ownerSlot whereIdx atFileEnd
      read gd pos rel coords permit receipt ids r = true) :
    checkG09FromSparseSiblingFrames523 (extra ++ frames) owner (extra.length+ownerSlot) whereIdx atFileEnd
      read gd pos rel coords permit receipt ids r = true := by
  obtain ⟨_,endOfFile,rows,source,quiet,t,complete,exact⟩ :=
    (g09_sparse_b6_is_exact_for_its_actual_reachable_frame_slice523 ..).mp accepts
  apply (g09_sparse_b6_is_exact_for_its_actual_reachable_frame_slice523 ..).mpr
  exact ⟨distinct,endOfFile,rows,unrelated_prefix_frames_do_not_change_the_exact_authored_sibling_write_batch523
    extra frames owner ownerSlot whereIdx rows source,quiet,t,complete,exact⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
