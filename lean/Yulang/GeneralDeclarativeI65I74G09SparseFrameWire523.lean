import Yulang.GeneralDeclarativeI65I74G09SparseFrames523

set_option maxHeartbeats 58000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

/-- Only needed original frames are realized. The wire's Nat indices
are indices in the uncontracted authored frame table. -/
def produceG09SparseFrameTree523 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) :
    Nat → I72.Request → Option TreeCode509
  | 0, _ => none
  | fuel+1, q => do
    let i ← actualFrameIndex523 frames q
    let event ← readEventFromActualFrameTable509 frames q i
    let sub ← assembleG09ForestWire523 (produceG09SparseFrameTree523 frames fuel) event.1.kids
    pure (.node i sub)

private theorem sparse_any_successful_forest_assembly_can_replay523 {p : FullProblem}
    (read : ReadActualEvents509 p) (make : I72.Request → Option TreeCode509)
    (correct : ∀ q w, make q = some w → ∃ t, replayOriginalTree509 read q w = some t)
    (qs : List I72.Request) (wire : ForestCode509)
    (generated : assembleG09ForestWire523 make qs = some wire) :
    ∃ f, replayOriginalForest509 read qs wire = some f := by
  induction qs generalizing wire with
  | nil =>
    have same : .nil = wire := Option.some.inj generated
    subst wire
    exact ⟨⟨[],.nil⟩,rfl⟩
  | cons q rest ih =>
    obtain ⟨a,h,m⟩ := Option.bind_eq_some_iff.mp generated
    obtain ⟨b,t,k⟩ := Option.bind_eq_some_iff.mp m
    have same : .cons a b = wire := Option.some.inj k
    subst wire
    obtain ⟨⟨d,first⟩,oldSlot⟩ := correct q a h
    obtain ⟨⟨ds,tail⟩,sub⟩ := ih b t
    exact ⟨⟨d::ds,.cons first tail⟩,by simp [replayOriginalForest509,oldSlot,sub]⟩

theorem sparse_frame_generated_tree_replays_the_uncollapsed_original_indices523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) (fuel : Nat)
    (q : I72.Request) (wire : TreeCode509) (built : produceG09SparseFrameTree523 frames fuel q = some wire) :
    ∃ tree, replayOriginalTree509 (readEventFromActualFrameTable509 frames) q wire = some tree := by
  induction fuel generalizing q wire with
  | zero => cases built
  | succ fuel ih =>
    obtain ⟨i,_,next⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨⟨e,c⟩,slot,rest⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨kids,compiled,shape⟩ := Option.bind_eq_some_iff.mp rest
    have same : .node i kids = wire := Option.some.inj shape
    subst wire
    obtain ⟨⟨ds,forest⟩,found⟩ := sparse_any_successful_forest_assembly_can_replay523
      (readEventFromActualFrameTable509 frames) (produceG09SparseFrameTree523 frames fuel) ih
      e.kids kids compiled
    exact ⟨⟨.node e.frame.decl.id ds,.node e c forest⟩,by simp [replayOriginalTree509,slot,found]⟩

private theorem sparse_addressed_forest_assembly_exact523 {p : FullProblem}
    (read : ReadActualEvents509 p) (fuel : Nat) (make : I72.Request → Option TreeCode509)
    (complete : ∀ q d (t : OriginalSelectedTree508 p q d), OriginalTreeAddressed509 read t →
      originalG09TreeHeight523 t ≤ fuel → ∃ w, make q = some w ∧ replayOriginalTree509 read q w = some ⟨d,t⟩)
    {qs ds} (f : OriginalSelectedForest508 p qs ds)
    (found : OriginalForestAddressed509 read f) (small : originalG09ForestHeight523 f ≤ fuel) :
    ∃ w, assembleG09ForestWire523 make qs = some w ∧ replayOriginalForest509 read qs w = some ⟨ds,f⟩ := by
  cases f with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons q d qs ds t rest =>
    change max (originalG09TreeHeight523 t) (originalG09ForestHeight523 rest) ≤ fuel at small
    obtain ⟨a,one,replayed⟩ := complete q d t found.1 (Nat.le_trans (Nat.le_max_left ..) small)
    obtain ⟨b,tail,back⟩ := sparse_addressed_forest_assembly_exact523 read fuel make complete rest found.2
      (Nat.le_trans (Nat.le_max_right ..) small)
    exact ⟨.cons a b,by simp [assembleG09ForestWire523,one,tail],by simp [replayOriginalForest509,replayed,back]⟩

theorem every_independently_addressed_sparse_tree_is_produced_at_its_actual_frame_indices523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (distinct : checkDistinctG09OriginalFrames523 frames = true) (fuel : Nat)
    {q d} (t : OriginalSelectedTree508 p q d) (source : OriginalTreeAddressed509 (readEventFromActualFrameTable509 frames) t)
    (small : originalG09TreeHeight523 t ≤ fuel) :
    ∃ w, produceG09SparseFrameTree523 frames fuel q = some w ∧
      replayOriginalTree509 (readEventFromActualFrameTable509 frames) q w = some ⟨d,t⟩ := by
  induction fuel generalizing q d with
  | zero => cases t; simp [originalG09TreeHeight523] at small
  | succ fuel ih =>
    cases t with
    | node e selected kids =>
      obtain ⟨⟨slot,found⟩,children⟩ := source
      have actual := a_distinct_original_frame_index_lookup_recovers_a_successful_slot_without_skipping_holes523
        frames distinct q found
      change originalG09ForestHeight523 kids + 1 ≤ fuel+1 at small
      obtain ⟨w,built,replayed⟩ := sparse_addressed_forest_assembly_exact523
        (readEventFromActualFrameTable509 frames) fuel (produceG09SparseFrameTree523 frames fuel)
        (fun _ _ t h short => ih t h short) kids children (by omega)
      exact ⟨.node slot w,by simp [produceG09SparseFrameTree523,actual,found,built],
        by simp [replayOriginalTree509,found,replayed]⟩

abbrev assembleG09SparseFrameForest523 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (fuel : Nat) := assembleG09ForestWire523 (produceG09SparseFrameTree523 frames fuel)

theorem every_independently_addressed_sparse_forest_is_produced_at_its_actual_frame_indices523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (distinct : checkDistinctG09OriginalFrames523 frames = true) (fuel : Nat)
    {qs ds} (f : OriginalSelectedForest508 p qs ds)
    (source : OriginalForestAddressed509 (readEventFromActualFrameTable509 frames) f)
    (small : originalG09ForestHeight523 f ≤ fuel) :
    ∃ w, assembleG09SparseFrameForest523 frames fuel qs = some w ∧
      replayOriginalForest509 (readEventFromActualFrameTable509 frames) qs w = some ⟨ds,f⟩ :=
  sparse_addressed_forest_assembly_exact523 (readEventFromActualFrameTable509 frames) fuel
    (produceG09SparseFrameTree523 frames fuel)
    (fun _ _ t h depth => every_independently_addressed_sparse_tree_is_produced_at_its_actual_frame_indices523
      frames distinct fuel t h depth) f source small

theorem every_generated_sparse_frame_forest_replays_its_actual_original_children523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (fuel : Nat) (qs : List I72.Request) (w : ForestCode509)
    (generated : assembleG09SparseFrameForest523 frames fuel qs = some w) :
    ∃ f, replayOriginalForest509 (readEventFromActualFrameTable509 frames) qs w = some f :=
  sparse_any_successful_forest_assembly_can_replay523 (readEventFromActualFrameTable509 frames)
    (produceG09SparseFrameTree523 frames fuel)
    (sparse_frame_generated_tree_replays_the_uncollapsed_original_indices523 frames fuel)
    qs w generated

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
