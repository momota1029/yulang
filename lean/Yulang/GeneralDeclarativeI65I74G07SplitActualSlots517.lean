import Yulang.GeneralDeclarativeI65I74G07SplitCellRoundtrip517
import Yulang.GeneralDeclarativeI65I74G07ReachableSourceCellCoverage516

set_option maxHeartbeats 20000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

structure SeparateOriginalInputs517 (p : FullProblem) where
  headAt : (q : I72.Request) → Nat → Option (OriginalHeadHeader517 p q)
  bodyAt : I72.Request → Nat → Option (List Nat)

def readFromSeparateInputs517 {p : FullProblem} (source : SeparateOriginalInputs517 p) :
    ReadActualEvents509 p := fun q i => do
  let h ← source.headAt q i
  let b ← source.bodyAt q i
  loadSplitCell517 h b

/-- Same raw slot and same full authored request on *both* sides. -/
def ReadsSeparateOriginalInputs517 {p : FullProblem} (source : SeparateOriginalInputs517 p)
    (row : PhysicalEvent509 p) : Prop :=
  ∃ i, source.headAt row.1 i = some (cellHeader517 row.2) ∧
    source.bodyAt row.1 i = some (bodyWordsOf517 row.2.1.frame)

def restoreListedCell517 {p : FullProblem} (row : PhysicalEvent509 p) : PhysicalEvent509 p :=
  ⟨row.1,restoredPhysicalCell517 row.2⟩

theorem a_single_actual_slot_reads_both_independent_inputs_and_the_normalized_cell517
    {p : FullProblem} (source : SeparateOriginalInputs517 p) (row : PhysicalEvent509 p)
    (actual : ReadsSeparateOriginalInputs517 source row) :
    SourceCellReadAtAnOriginalSlot516 (readFromSeparateInputs517 source) (restoreListedCell517 row) := by
  obtain ⟨i,head,body⟩ := actual
  exact ⟨i,by simp only [restoreListedCell517,readFromSeparateInputs517,head,body,
    Bind.bind,Option.bind,separate_original_head_and_words_replay_exactly_the_normalized_original_cell517]⟩

theorem reindexing_identical_sorted_children_does_not_readdress_any_cell517
    {p ds} {qs other : List I72.Request} (equal : qs = other)
    (forest : OriginalSelectedForest508 p qs ds) :
    originalForestEventPreorder509 (reindexOriginalForestByEqualChildren516 equal forest) =
      originalForestEventPreorder509 forest := by
  cases equal
  rfl

mutual
theorem normalized_tree_replay_visits_the_same_preorder_of_physical_cells517
    {p q d} (t : OriginalSelectedTree508 p q d) :
    originalEventPreorder509 (restoreFiniteSelectedTree516 t) =
      (originalEventPreorder509 t).map restoreListedCell517 := by
  cases t with
  | node e choice kids =>
    simp only [restoreFiniteSelectedTree516,originalEventPreorder509,List.map_cons,
      reindexing_identical_sorted_children_does_not_readdress_any_cell517,
      normalized_forest_replay_visits_the_same_preorder_of_physical_cells517 kids]
    rfl

theorem normalized_forest_replay_visits_the_same_preorder_of_physical_cells517
    {p qs ds} (f : OriginalSelectedForest508 p qs ds) :
    originalForestEventPreorder509 (restoreFiniteSelectedForest516 f) =
      (originalForestEventPreorder509 f).map restoreListedCell517 := by
  cases f with
  | nil => rfl
  | cons first rest =>
    simp only [restoreFiniteSelectedForest516,originalForestEventPreorder509,List.map_append,
      normalized_tree_replay_visits_the_same_preorder_of_physical_cells517 first,
      normalized_forest_replay_visits_the_same_preorder_of_physical_cells517 rest]
end

theorem same_source_slots_for_one_original_anchor_cover_all_its_normalized_cells517
    {p s k lo hi uKey r} (a : OriginalSelectedWriteAnchor515 (p := p) s k lo hi uKey r)
    (source : SeparateOriginalInputs517 p)
    (aligned : ∀ row ∈ originalEventPreorder509 a.tree, ReadsSeparateOriginalInputs517 source row) :
    ∀ row ∈ originalEventPreorder509 (restoreFiniteOriginalReportAnchor516 a).tree,
      SourceCellReadAtAnOriginalSlot516 (readFromSeparateInputs517 source) row := by
  intro row visit
  change row ∈ originalEventPreorder509 (restoreFiniteSelectedTree516 a.tree) at visit
  rw [normalized_tree_replay_visits_the_same_preorder_of_physical_cells517] at visit
  obtain ⟨old,whereIn,rfl⟩ := List.mem_map.mp visit
  exact a_single_actual_slot_reads_both_independent_inputs_and_the_normalized_cell517
    source old (aligned old whereIn)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
