import Yulang.GeneralDeclarativeI65I74G09SiblingWireCompleteness523

set_option maxHeartbeats 56000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

/-- Maximum original occurrence depth in the supplied finite physical
catalogue. This is not an estimate for general solver termination. -/
def g09PhysicalDepth523 {p : FullProblem} (table : List (PhysicalEvent509 p)) : Nat :=
  (table.map (fun row => row.1.occurrence.length)).foldr Nat.max 0

private theorem depth_of_catalogue_member523 {p : FullProblem}
    (table : List (PhysicalEvent509 p)) (e : PhysicalEvent509 p) (seen : e ∈ table) :
    e.1.occurrence.length ≤ g09PhysicalDepth523 table := by
  induction table with
  | nil => cases seen
  | cons row rest ih =>
    change e.1.occurrence.length ≤ max row.1.occurrence.length (g09PhysicalDepth523 rest)
    rcases List.mem_cons.mp seen with same|later
    · subst e
      exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

theorem every_actually_read_event_has_at_most_the_original_table_depth523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    {q : I72.Request} {idx : Nat} {e : ActualEventCell509 p q}
    (here : readOriginalEventTable509 table q idx = some e) :
    q.occurrence.length ≤ g09PhysicalDepth523 table := by
  have found := (physical_event_table_replays_its_whole_same_request_and_no_other509 ..).mp here
  exact depth_of_catalogue_member523 table ⟨q,e⟩ (List.mem_of_getElem? found)

theorem any_literal_where_child_has_exactly_one_more_occurrence_component523
    {s : I72.State} {q : I72.Request} (e : Event s q)
    (child : I72.Request) (literal : child ∈ e.kids) :
    child.occurrence.length = q.occurrence.length + 1 := by
  unfold Event.kids GeneralDeclarativeI65.frameWhereKids400 GeneralDeclarativeI65.children at literal
  obtain ⟨⟨e,i⟩,_,rfl⟩ := List.mem_map.mp literal
  simp

mutual
theorem actual_addressed_tree_height_is_bounded_by_the_original_catalogue_depth523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    {q : I72.Request} {d} (t : OriginalSelectedTree508 p q d)
    (read : OriginalTreeAddressed509 (readOriginalEventTable509 table) t) :
    originalG09TreeHeight523 t + q.occurrence.length ≤ g09PhysicalDepth523 table + 1 := by
  cases t with
  | node e _ kids =>
    obtain ⟨⟨_,hit⟩,sub⟩ := read
    have atOwner := every_actually_read_event_has_at_most_the_original_table_depth523 table hit
    have depth := actual_addressed_forest_height_is_bounded_at_its_literal_level523 table kids sub
      (q.occurrence.length+1) (by omega) (any_literal_where_child_has_exactly_one_more_occurrence_component523 e)
    change originalG09ForestHeight523 kids + 1 + q.occurrence.length ≤ _
    omega

theorem actual_addressed_forest_height_is_bounded_at_its_literal_level523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    {qs ds} (f : OriginalSelectedForest508 p qs ds)
    (read : OriginalForestAddressed509 (readOriginalEventTable509 table) f)
    (level : Nat) (inside : level ≤ g09PhysicalDepth523 table + 1)
    (literal : ∀ q ∈ qs, q.occurrence.length = level) :
    originalG09ForestHeight523 f + level ≤ g09PhysicalDepth523 table + 1 := by
  cases f with
  | nil => simpa [originalG09ForestHeight523] using inside
  | @cons q d qs ds head tail =>
    have h := actual_addressed_tree_height_is_bounded_by_the_original_catalogue_depth523 table head read.1
    have atHead := literal q List.mem_cons_self
    rw [atHead] at h
    have t := actual_addressed_forest_height_is_bounded_at_its_literal_level523 table tail read.2 level inside
      (fun q member => literal q (List.mem_cons_of_mem _ member))
    change max (originalG09TreeHeight523 head) (originalG09ForestHeight523 tail) + level ≤ _
    omega
end

/-- Automatic wire construction only from the independent finite table.
Duplicate whole requests in this stricter adapter are a blocked
producer, not a semantic disapproval. -/
def produceG09SiblingPassFromPhysicalTable523 {p : FullProblem}
    (table : List (PhysicalEvent509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat) : Option ForestCode509 :=
  if checkDistinctActualSiblingRequests523 table then
    produceG09SiblingPassWire523 table (g09PhysicalDepth523 table - owner.occurrence.length) owner ownerSlot whereIdx
  else none

theorem the_computed_physical_depth_suffices_for_every_addressed_original_sibling_slice523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (checked : checkDistinctActualSiblingRequests523 table = true)
    (owner : I72.Request) (ownerSlot whereIdx : Nat) (rows : List (RetainedEquation p.state.base))
    (source : OriginalG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx rows) :
    ∃ wire, produceG09SiblingPassFromPhysicalTable523 table owner ownerSlot whereIdx = some wire ∧
      readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx wire = some rows := by
  obtain ⟨parent,atOwner,atFocus,ds,forest,addressed,rfl⟩ := source
  have ownerDepth := every_actually_read_event_has_at_most_the_original_table_depth523 table atOwner
  have otherDepth := actual_addressed_forest_height_is_bounded_at_its_literal_level523 table forest addressed
    (owner.occurrence.length+1) (by omega)
    (fun child member => any_literal_where_child_has_exactly_one_more_occurrence_component523 parent.1 child
      (List.mem_of_mem_eraseIdx member))
  obtain ⟨wire,built,replayed⟩ := production_reconstructs_every_addressed_forest_with_enough_original_height523
    table checked (g09PhysicalDepth523 table - owner.occurrence.length) forest addressed (by omega)
  have eq := (original_where_demand_compare_iff_same_occurrence_and_all_fields523 p.root p.root).mpr rfl
  exact ⟨wire,
    by simp [produceG09SiblingPassFromPhysicalTable523,produceG09SiblingPassWire523,checked,atOwner,atFocus,eq,built],
    by simp [readG09SiblingRows523,atOwner,atFocus,eq,replayed]⟩

theorem every_automatically_produced_g09_wire_replays_the_original_full_sibling_slice523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (owner : I72.Request) (ownerSlot whereIdx : Nat) (wire : ForestCode509)
    (built : produceG09SiblingPassFromPhysicalTable523 table owner ownerSlot whereIdx = some wire) :
    ∃ rows, readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx wire = some rows ∧
      OriginalG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx rows := by
  by_cases checked : checkDistinctActualSiblingRequests523 table = true
  · simp only [produceG09SiblingPassFromPhysicalTable523,checked,ite_true] at built
    exact every_generated_g09_sibling_pass_reads_all_other_original_children523
      table _ owner ownerSlot whereIdx wire built
  · simp [produceG09SiblingPassFromPhysicalTable523,checked] at built

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
