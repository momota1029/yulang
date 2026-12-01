import Yulang.GeneralDeclarativeI65I74G09SiblingEventObservables523

set_option maxHeartbeats 52000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

private theorem sibling_shape_cast_keeps_address523
    {p : FullProblem} {read : ReadActualEvents509 p} {xs ys ds : _}
    (same : xs = ys) (f : OriginalSelectedForest508 p ys ds)
    (h : OriginalForestAddressed509 read f) :
    OriginalForestAddressed509 read (show OriginalSelectedForest508 p xs ds from same.symm ▸ f) := by
  cases same
  exact h

private theorem sibling_shape_cast_keeps_writes523
    {p : FullProblem} {xs ys ds : _}
    (same : xs = ys) (f : OriginalSelectedForest508 p ys ds) :
    exactForestWrites508 (show OriginalSelectedForest508 p xs ds from same.symm ▸ f) =
      exactForestWrites508 f := by
  cases same
  rfl

mutual
theorem observable_sibling_events_determine_the_original_tree_write_sequence523
    {p : FullProblem} {read : ReadActualEvents509 p}
    (coherent : CoherentG09SiblingObservations523 read)
    {q d e} (a : OriginalSelectedTree508 p q d) (b : OriginalSelectedTree508 p q e)
    (left : OriginalTreeAddressed509 read a) (right : OriginalTreeAddressed509 read b) :
    exactTreeWrites508 a = exactTreeWrites508 b := by
  cases a with
  | node ae ac af =>
    cases b with
    | node be bc bf =>
      obtain ⟨⟨i,ha⟩,aa⟩ := left
      obtain ⟨⟨j,hb⟩,bb⟩ := right
      obtain ⟨_,sameKids,sameWrites⟩ := coherent q i j ⟨ae,ac⟩ ⟨be,bc⟩ ha hb
      let bf' : OriginalSelectedForest508 p ae.kids _ := sameKids.symm ▸ bf
      have bfAt : OriginalForestAddressed509 read bf' := sibling_shape_cast_keeps_address523 sameKids bf bb
      have wire := observable_sibling_events_determine_the_original_forest_write_sequence523 coherent af bf' aa bfAt
      have rest := wire.trans (sibling_shape_cast_keeps_writes523 sameKids bf)
      change Check408.encodedEventWrites ae ++ exactForestWrites508 af =
        Check408.encodedEventWrites be ++ exactForestWrites508 bf
      rw [sameWrites,rest]

theorem observable_sibling_events_determine_the_original_forest_write_sequence523
    {p : FullProblem} {read : ReadActualEvents509 p}
    (coherent : CoherentG09SiblingObservations523 read)
    {qs ds es} (a : OriginalSelectedForest508 p qs ds) (b : OriginalSelectedForest508 p qs es)
    (left : OriginalForestAddressed509 read a) (right : OriginalForestAddressed509 read b) :
    exactForestWrites508 a = exactForestWrites508 b := by
  cases a with
  | nil => cases b; rfl
  | cons atree aforest =>
    cases b with
    | cons btree bforest =>
      change exactTreeWrites508 atree ++ exactForestWrites508 aforest =
        exactTreeWrites508 btree ++ exactForestWrites508 bforest
      rw [observable_sibling_events_determine_the_original_tree_write_sequence523 coherent atree btree left.1 right.1,
        observable_sibling_events_determine_the_original_forest_write_sequence523 coherent aforest bforest left.2 right.2]
end

theorem the_old_named_sibling_observations_fix_the_exact_physical_write_batch_without_proof_equality523
    {p : FullProblem} {read : ReadActualEvents509 p}
    (coherent : CoherentG09SiblingObservations523 read) {owner : I72.Request} {ownerSlot whereIdx}
    {a b : List (RetainedEquation p.state.base)}
    (left : OriginalG09SiblingRows523 read owner ownerSlot whereIdx a)
    (right : OriginalG09SiblingRows523 read owner ownerSlot whereIdx b) :
    a.map decodeRowWrite509 = b.map decodeRowWrite509 := by
  obtain ⟨pa,ha,_,_,af,aa,rfl⟩ := left
  obtain ⟨pb,hb,_,_,bf,bb,rfl⟩ := right
  have same : pa = pb := Option.some.inj (ha.symm.trans hb)
  subst pb
  rw [physical_forest_rows_reencode_the_exact_preorder_writes509,
    physical_forest_rows_reencode_the_exact_preorder_writes509]
  exact observable_sibling_events_determine_the_original_forest_write_sequence523 coherent af bf aa bb

theorem same_exact_physical_write_observations_give_the_same_final_retained_phase523
    {p : FullProblem} (atFileEnd : Bool) {a b : List (RetainedEquation p.state.base)}
    (eq : a.map decodeRowWrite509 = b.map decodeRowWrite509) :
    g09EpochFromRetainedRows523 p atFileEnd a = g09EpochFromRetainedRows523 p atFileEnd b := by
  have quiet (rows : List (RetainedEquation p.state.base)) : PhysicalBatchAlreadyRetained523 p rows ↔
        ∀ w ∈ rows.map decodeRowWrite509, ∃ retained ∈ p.state.retained, decodeRowWrite509 retained = w := by
    constructor
    · intro old w found
      obtain ⟨row,atRow,rfl⟩ := List.mem_map.mp found
      exact old row atRow
    · intro old row found
      exact old (decodeRowWrite509 row) (List.mem_map.mpr ⟨row,found,rfl⟩)
  have h : PhysicalBatchAlreadyRetained523 p a ↔ PhysicalBatchAlreadyRetained523 p b := by
    rw [quiet a,quiet b,eq]
  have finalEq : g09EpochFromRetainedRows523 p atFileEnd a = .stableFileEnd ↔
      g09EpochFromRetainedRows523 p atFileEnd b = .stableFileEnd := by
    rw [g09_retained_epoch_is_final_iff_at_file_end_with_no_novel_literal_sibling_write523,
      g09_retained_epoch_is_final_iff_at_file_end_with_no_novel_literal_sibling_write523,h]
  cases left : g09EpochFromRetainedRows523 p atFileEnd a <;>
    cases right : g09EpochFromRetainedRows523 p atFileEnd b <;> simp_all

theorem an_observationally_coherent_source_table_never_changes_g09_phase_by_switching_proof_wires523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (ok : checkG09TableObservations523 table = true) {owner : I72.Request} {ownerSlot whereIdx}
    {a b : ForestCode509} {left right : List (RetainedEquation p.state.base)}
    (ha : readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx a = some left)
    (hb : readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx b = some right)
    (atFileEnd : Bool) :
    g09EpochFromRetainedRows523 p atFileEnd left = g09EpochFromRetainedRows523 p atFileEnd right := by
  have obs := a_checked_g09_observation_table_agrees_across_independently_read_proofs523 table ok
  have equal := the_old_named_sibling_observations_fix_the_exact_physical_write_batch_without_proof_equality523 obs
    (a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523
      (readOriginalEventTable509 table) owner ownerSlot whereIdx a left ha)
    (a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523
      (readOriginalEventTable509 table) owner ownerSlot whereIdx b right hb)
  exact same_exact_physical_write_observations_give_the_same_final_retained_phase523 atFileEnd equal

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
