import Yulang.GeneralDeclarativeI65I74G09SparseFrameWire523

set_option maxHeartbeats 57000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

def sparseG09FrameDepth523 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) : Nat :=
  (frames.map (fun row => row.1.occurrence.length)).foldr Nat.max 0

private theorem depth_of_actual_frame_member523 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (frame : PhysicalOriginalFrame509 p) (h : frame ∈ frames) :
    frame.1.occurrence.length ≤ sparseG09FrameDepth523 frames := by
  induction frames with
  | nil => cases h
  | cons a as ih =>
    change frame.1.occurrence.length ≤ max a.1.occurrence.length (sparseG09FrameDepth523 as)
    rcases List.mem_cons.mp h with rfl|later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

private theorem reachable_sparse_frame_depth_bound523 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    {q : I72.Request} {i : Nat} {e : ActualEventCell509 p q}
    (hit : readEventFromActualFrameTable509 frames q i = some e) :
    q.occurrence.length ≤ sparseG09FrameDepth523 frames := by
  obtain ⟨f,here,_⟩ := (actual_frame_table_never_accepts_an_unplaced_event509 ..).mp hit
  exact depth_of_actual_frame_member523 frames ⟨q,f⟩ (List.mem_of_getElem? here)

mutual
theorem a_sparse_original_tree_bound_uses_original_path_depth_even_with_unavailable_frames523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) {q d}
    (t : OriginalSelectedTree508 p q d) (a : OriginalTreeAddressed509 (readEventFromActualFrameTable509 frames) t) :
    originalG09TreeHeight523 t + q.occurrence.length ≤ sparseG09FrameDepth523 frames + 1 := by
  cases t with
  | node e _ kids =>
    obtain ⟨⟨_,found⟩,many⟩ := a
    have here := reachable_sparse_frame_depth_bound523 frames found
    have height := a_sparse_original_forest_bound_uses_original_path_depth523 frames kids many
      (q.occurrence.length+1) (by omega) (any_literal_where_child_has_exactly_one_more_occurrence_component523 e)
    change originalG09ForestHeight523 kids + 1 + q.occurrence.length ≤ _
    omega

theorem a_sparse_original_forest_bound_uses_original_path_depth523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) {qs ds}
    (f : OriginalSelectedForest508 p qs ds) (a : OriginalForestAddressed509 (readEventFromActualFrameTable509 frames) f)
    (level : Nat) (inside : level ≤ sparseG09FrameDepth523 frames+1)
    (physical : ∀ q ∈ qs,q.occurrence.length = level) :
    originalG09ForestHeight523 f + level ≤ sparseG09FrameDepth523 frames+1 := by
  cases f with
  | nil => simpa [originalG09ForestHeight523] using inside
  | @cons q d qs ds front later =>
    have one := a_sparse_original_tree_bound_uses_original_path_depth_even_with_unavailable_frames523 frames front a.1
    rw [physical q List.mem_cons_self] at one
    have rest := a_sparse_original_forest_bound_uses_original_path_depth523 frames later a.2 level inside
      (fun q h => physical q (List.mem_cons_of_mem _ h))
    change max (originalG09TreeHeight523 front) (originalG09ForestHeight523 later) + level ≤ _
    omega
end

def produceG09SparseSiblingFramePass523 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (owner : I72.Request) (ownerSlot whereIdx : Nat) : Option ForestCode509 :=
  if checkDistinctG09OriginalFrames523 frames then do
    let parent ← readEventFromActualFrameTable509 frames owner ownerSlot
    let focal ← parent.1.kids[whereIdx]?
    if eqOriginalWhereDemand523 focal p.root then
      assembleG09SparseFrameForest523 frames (sparseG09FrameDepth523 frames - owner.occurrence.length)
        (parent.1.kids.eraseIdx whereIdx)
    else none
  else none

theorem the_sparse_frame_pass_finds_every_independently_addressed_slice_without_realizing_unrelated_b6_523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (actual : checkDistinctG09OriginalFrames523 frames = true)
    (owner : I72.Request) (ownerSlot whereIdx : Nat) (rows : List (RetainedEquation p.state.base))
    (source : OriginalG09SiblingRows523 (readEventFromActualFrameTable509 frames) owner ownerSlot whereIdx rows) :
    ∃ wire, produceG09SparseSiblingFramePass523 frames owner ownerSlot whereIdx = some wire ∧
      readG09SiblingRows523 (readEventFromActualFrameTable509 frames) owner ownerSlot whereIdx wire = some rows := by
  obtain ⟨parent,atOwner,atFocus,ds,forest,visible,rfl⟩ := source
  have base := reachable_sparse_frame_depth_bound523 frames atOwner
  have below := a_sparse_original_forest_bound_uses_original_path_depth523 frames forest visible
    (owner.occurrence.length+1) (by omega)
    (fun q h => any_literal_where_child_has_exactly_one_more_occurrence_component523 parent.1 q
      (List.mem_of_mem_eraseIdx h))
  obtain ⟨wire,build,back⟩ := every_independently_addressed_sparse_forest_is_produced_at_its_actual_frame_indices523
    frames actual (sparseG09FrameDepth523 frames - owner.occurrence.length) forest visible (by omega)
  have eq := (original_where_demand_compare_iff_same_occurrence_and_all_fields523 p.root p.root).mpr rfl
  exact ⟨wire,by simp [produceG09SparseSiblingFramePass523,actual,atOwner,atFocus,eq,build],
    by simp [readG09SiblingRows523,atOwner,atFocus,eq,back]⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
