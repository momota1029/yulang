import Yulang.GeneralDeclarativeI65I74G09SparseFrameExtension523

set_option maxHeartbeats 56000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
open SourceSupport502 (SourceLedger502)
open CandidateTape485 (CandidateVisitKey485 G05SignedReceipt489)
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

private theorem every_literal_child_path_extends_its_own_parent_path523
    {s : I72.State} {q : I72.Request} (event : Event s q)
    (a : I72.Request) (h : a ∈ event.kids) : q.occurrence <+: a.occurrence := by
  unfold Event.kids GeneralDeclarativeI65.frameWhereKids400 GeneralDeclarativeI65.children at h
  obtain ⟨⟨_,i⟩,_,rfl⟩ := List.mem_map.mp h
  exact ⟨[i],rfl⟩

private theorem a_read_in_the_current_owner_subtree_cannot_come_from_an_unrelated_prefix523
    {p : FullProblem} (extra frames : List (PhysicalOriginalFrame509 p)) (owner q : I72.Request)
    (outside : ∀ f ∈ extra, ¬ owner.occurrence <+: f.1.occurrence)
    (inside : owner.occurrence <+: q.occurrence)
    (i : Nat) (cell : ActualEventCell509 p q)
    (looked : readEventFromActualFrameTable509 (extra ++ frames) q i = some cell) :
    readEventFromActualFrameTable509 frames q (i-extra.length) = some cell := by
  obtain ⟨fr,raw,build⟩ := (actual_frame_table_never_accepts_an_unplaced_event509 ..).mp looked
  by_cases early : i < extra.length
  · have fromExtra : extra[i]? = some ⟨q,fr⟩ := by
      rwa [List.getElem?_append_left early] at raw
    exact False.elim (outside ⟨q,fr⟩ (List.mem_of_getElem? fromExtra) inside)
  · have later : extra.length ≤ i := by omega
    rw [List.getElem?_append_right later] at raw
    exact (actual_frame_table_never_accepts_an_unplaced_event509 ..).mpr ⟨fr,raw,build⟩

mutual
private theorem removing_an_unrelated_prefix_keeps_an_addressed_tree523
    {p : FullProblem} (extra frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request)
    (outside : ∀ f ∈ extra, ¬ owner.occurrence <+: f.1.occurrence) {q d}
    (inside : owner.occurrence <+: q.occurrence) (a : OriginalSelectedTree508 p q d)
    (known : OriginalTreeAddressed509 (readEventFromActualFrameTable509 (extra ++ frames)) a) :
    OriginalTreeAddressed509 (readEventFromActualFrameTable509 frames) a := by
  cases a with
  | node ev _ kids =>
    obtain ⟨⟨i,looked⟩,sub⟩ := known
    exact ⟨⟨i-extra.length,a_read_in_the_current_owner_subtree_cannot_come_from_an_unrelated_prefix523
      extra frames owner q outside inside i _ looked⟩,
      removing_an_unrelated_prefix_keeps_an_addressed_forest523 extra frames owner outside kids
        (fun c h => inside.trans (every_literal_child_path_extends_its_own_parent_path523 ev c h)) sub⟩

private theorem removing_an_unrelated_prefix_keeps_an_addressed_forest523
    {p : FullProblem} (extra frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request)
    (outside : ∀ f ∈ extra, ¬ owner.occurrence <+: f.1.occurrence) {qs ds}
    (a : OriginalSelectedForest508 p qs ds)
    (inside : ∀ q ∈ qs, owner.occurrence <+: q.occurrence)
    (known : OriginalForestAddressed509 (readEventFromActualFrameTable509 (extra ++ frames)) a) :
    OriginalForestAddressed509 (readEventFromActualFrameTable509 frames) a := by
  cases a with
  | nil => trivial
  | @cons q d qs ds first rest =>
    exact ⟨removing_an_unrelated_prefix_keeps_an_addressed_tree523 extra frames owner outside
      (inside q List.mem_cons_self) first known.1,
      removing_an_unrelated_prefix_keeps_an_addressed_forest523 extra frames owner outside rest
        (fun q h => inside q (List.mem_cons_of_mem _ h)) known.2⟩
end

theorem adding_a_source_prefix_outside_the_owner_subtree_leaves_exact_sibling_rows_in_both_directions523
    {p : FullProblem} (extra frames : List (PhysicalOriginalFrame509 p))
    (owner : I72.Request) (ownerSlot whereIdx : Nat) (rows : List (RetainedEquation p.state.base))
    (outside : ∀ f ∈ extra, ¬ owner.occurrence <+: f.1.occurrence) :
    OriginalG09SiblingRows523 (readEventFromActualFrameTable509 (extra ++ frames))
        owner (extra.length+ownerSlot) whereIdx rows ↔
      OriginalG09SiblingRows523 (readEventFromActualFrameTable509 frames) owner ownerSlot whereIdx rows := by
  constructor
  · rintro ⟨parent,seen,focal,ds,forest,source,record⟩
    have read := a_read_in_the_current_owner_subtree_cannot_come_from_an_unrelated_prefix523
      extra frames owner owner outside ⟨[],by simp⟩ (extra.length+ownerSlot) parent seen
    have originalRead : readEventFromActualFrameTable509 frames owner ownerSlot = some parent := by
      have offset : extra.length+ownerSlot-extra.length = ownerSlot := by omega
      simpa only [offset] using read
    exact ⟨parent,originalRead,focal,ds,forest,
      removing_an_unrelated_prefix_keeps_an_addressed_forest523 extra frames owner outside forest
        (fun child h => every_literal_child_path_extends_its_own_parent_path523 parent.1 child
          (List.mem_of_mem_eraseIdx h)) source,record⟩
  · exact unrelated_prefix_frames_do_not_change_the_exact_authored_sibling_write_batch523
      extra frames owner ownerSlot whereIdx rows

theorem sparse_g09_is_invariant_under_original_frame_prefixes_outside_its_owner_subtree523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (extra frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request)
    (ownerSlot whereIdx : Nat) (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result)
    (outside : ∀ f ∈ extra, ¬ owner.occurrence <+: f.1.occurrence)
    (was : checkDistinctG09OriginalFrames523 frames = true)
    (isNow : checkDistinctG09OriginalFrames523 (extra++frames) = true) :
    checkG09FromSparseSiblingFrames523 (extra++frames) owner (extra.length+ownerSlot) whereIdx atFileEnd
      read gd pos rel coords permit receipt ids r =
    checkG09FromSparseSiblingFrames523 frames owner ownerSlot whereIdx atFileEnd
      read gd pos rel coords permit receipt ids r := by
  apply Bool.eq_iff_iff.mpr
  rw [g09_sparse_b6_is_exact_for_its_actual_reachable_frame_slice523,
    g09_sparse_b6_is_exact_for_its_actual_reachable_frame_slice523,isNow,was]
  simp only [true_and,adding_a_source_prefix_outside_the_owner_subtree_leaves_exact_sibling_rows_in_both_directions523
    extra frames owner ownerSlot whereIdx _ outside]

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
