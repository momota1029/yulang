import Yulang.GeneralDeclarativeI65I74G09SiblingRetainedTransport523

set_option maxHeartbeats 50000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

private theorem original_table_keys_preserved_by_retained_append523
    {p : FullProblem} (added : List (RetainedEquation p.state.base)) (table : List (PhysicalEvent509 p)) :
    (retargetG09PhysicalTable523 added table).map Sigma.fst = table.map Sigma.fst := by
  simp [retargetG09PhysicalTable523,List.map_map,Function.comp_def]

theorem the_table_audit_and_maximum_source_depth_survive_retained_only_updates523
    {p : FullProblem} (added : List (RetainedEquation p.state.base)) (table : List (PhysicalEvent509 p)) :
    checkDistinctActualSiblingRequests523 (retargetG09PhysicalTable523 added table) =
      checkDistinctActualSiblingRequests523 table ∧
    g09PhysicalDepth523 (retargetG09PhysicalTable523 added table) = g09PhysicalDepth523 table := by
  constructor
  · simp [checkDistinctActualSiblingRequests523,original_table_keys_preserved_by_retained_append523]
  · simp [g09PhysicalDepth523,retargetG09PhysicalTable523,List.map_map,Function.comp_def]

private theorem first_scope_index_unchanged523 {p : FullProblem}
    (added : List (RetainedEquation p.state.base)) (table : List (PhysicalEvent509 p)) (q : I72.Request) :
    firstG09OriginalEventIndex523 (retargetG09PhysicalTable523 added table) q =
      firstG09OriginalEventIndex523 table q := by
  simp [firstG09OriginalEventIndex523,retargetG09PhysicalTable523,Function.comp_def]

theorem the_generated_source_tree_wire_does_not_change_when_only_retained_rows_are_installed523
    {p : FullProblem} (added : List (RetainedEquation p.state.base)) (table : List (PhysicalEvent509 p)) (fuel : Nat) :
    produceG09TreeWire523 (retargetG09PhysicalTable523 added table) fuel = produceG09TreeWire523 table fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext q
    simp only [produceG09TreeWire523,first_scope_index_unchanged523,
      source_table_lookup_commutes_with_an_exact_retained_only_append523,
      retargetG09OriginalEventReader523,ih]
    cases found : firstG09OriginalEventIndex523 table q with
    | none => rfl
    | some idx =>
      cases cell : readOriginalEventTable509 table q idx <;> simp [cell,retargetG09OriginalCell523] <;> rfl

theorem the_same_original_sibling_wire_is_recomputed_after_retained_only_updates523
    {p : FullProblem} (added : List (RetainedEquation p.state.base)) (table : List (PhysicalEvent509 p))
    (owner : I72.Request) (ownerSlot whereIdx : Nat) :
    produceG09SiblingPassFromPhysicalTable523 (retargetG09PhysicalTable523 added table) owner ownerSlot whereIdx =
      produceG09SiblingPassFromPhysicalTable523 table owner ownerSlot whereIdx := by
  obtain ⟨sameChecks,sameDepth⟩ := the_table_audit_and_maximum_source_depth_survive_retained_only_updates523 added table
  simp only [produceG09SiblingPassFromPhysicalTable523,sameChecks,sameDepth]
  by_cases unique : checkDistinctActualSiblingRequests523 table = true
  · simp only [unique,ite_true,produceG09SiblingPassWire523,
      source_table_lookup_commutes_with_an_exact_retained_only_append523,
      retargetG09OriginalEventReader523,produceG09ForestWire523,
      the_generated_source_tree_wire_does_not_change_when_only_retained_rows_are_installed523]
    cases cell : readOriginalEventTable509 table owner ownerSlot <;> rfl
  · simp [unique]

theorem exact_replay_after_installation_verifies_that_the_same_original_sibling_batch_is_now_quiet523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (wire : ForestCode509) (rows : List (RetainedEquation p.state.base))
    (built : produceG09SiblingPassFromPhysicalTable523 table owner ownerSlot whereIdx = some wire)
    (observed : readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx wire = some rows) :
    let p₂ := applyNovelG09Rows523 p rows
    let after := retargetG09PhysicalTable523 (novelG09Rows523 p rows) table
    produceG09SiblingPassFromPhysicalTable523 after owner ownerSlot whereIdx = some wire ∧
    readG09SiblingRows523 (readOriginalEventTable509 after) owner ownerSlot whereIdx wire = some rows ∧
    g09EpochFromRetainedRows523 p₂ true rows = .stableFileEnd := by
  have known := a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523
    (readOriginalEventTable509 table) owner ownerSlot whereIdx wire rows observed
  have received := the_original_sibling_table_can_reproduce_the_same_batch_after_installing_only_its_fresh_rows523 table known
  have checked : checkDistinctActualSiblingRequests523 table = true := by
    cases h : checkDistinctActualSiblingRequests523 table with
    | true => rfl
    | false => simp [produceG09SiblingPassFromPhysicalTable523,h] at built
  let after := retargetG09PhysicalTable523 (novelG09Rows523 p rows) table
  have checkedAfter : checkDistinctActualSiblingRequests523 after = true :=
    (the_table_audit_and_maximum_source_depth_survive_retained_only_updates523 _ table).1.trans checked
  obtain ⟨w,found,replayed⟩ :=
    the_computed_physical_depth_suffices_for_every_addressed_original_sibling_slice523
      after checkedAfter owner ownerSlot whereIdx rows received.1
  have still : produceG09SiblingPassFromPhysicalTable523 after owner ownerSlot whereIdx = some wire :=
    (the_same_original_sibling_wire_is_recomputed_after_retained_only_updates523 _ table owner ownerSlot whereIdx).trans built
  have same := Option.some.inj (found.symm.trans still)
  subst w
  exact ⟨still,replayed,
    (g09_retained_epoch_is_final_iff_at_file_end_with_no_novel_literal_sibling_write523 ..).mpr
      ⟨rfl,received.2⟩⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
