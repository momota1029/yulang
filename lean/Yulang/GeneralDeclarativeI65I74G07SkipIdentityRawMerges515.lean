import Yulang.GeneralDeclarativeI65I74G07HoistedDagC415Packet515

set_option maxHeartbeats 17000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414 (allRawRows496 boundNames496 boundGenerators496 visibleVariablePairs496)

theorem merging_equal_alias_labels_keeps_the_entire_ordered_table515
    (t : RawAliasRepresentativeTable513) (a b : Nat) (eq : t.lookup a = t.lookup b) :
    mergeStoredAliasLabels513 t a b = t := by
  cases t with
  | mk addresses =>
    unfold mergeStoredAliasLabels513
    dsimp only
    congr 1
    refine Eq.trans ?_ (List.map_id addresses)
    apply List.map_congr_left
    intro row _
    rcases row with ⟨key,value⟩
    by_cases coincident : value = (RawAliasRepresentativeTable513.mk addresses).lookup a
    · simp [coincident,eq.symm]
    · simp [coincident]

def skipEqualRawMerge515 (t : RawAliasRepresentativeTable513) (a b : Nat) :
    RawAliasRepresentativeTable513 :=
  if a == b then t
  else
    let left := t.lookup a
    let right := t.lookup b
    if left == right then t
    else ⟨t.addresses.map fun row => (row.1,if row.2 = left then right else row.2)⟩

theorem skipping_identity_merges_preserves_every_raw_alias_update515
    (t : RawAliasRepresentativeTable513) (a b : Nat) :
    skipEqualRawMerge515 t a b = mergeStoredAliasLabels513 t a b := by
  unfold skipEqualRawMerge515
  split
  next same =>
    exact (merging_equal_alias_labels_keeps_the_entire_ordered_table515 t a b
      (congrArg t.lookup (beq_iff_eq.mp same))).symm
  next =>
    dsimp only
    split
    next same =>
      exact (merging_equal_alias_labels_keeps_the_entire_ordered_table515 t a b (beq_iff_eq.mp same)).symm
    next => rfl

def collectNontrivialRawAliasMerges515 (names : List Nat) (edges : List (Nat × Nat)) :
    RawAliasRepresentativeTable513 :=
  edges.foldr (fun x tab => skipEqualRawMerge515 tab x.1 x.2) (identityRawAliasTable513 names)

theorem skipping_raw_identity_updates_preserves_the_entire_fold_table515
    (names : List Nat) (edges : List (Nat × Nat)) :
    collectNontrivialRawAliasMerges515 names edges = collectAliasClassesFromEdges513 names edges := by
  simp only [collectNontrivialRawAliasMerges515,collectAliasClassesFromEdges513,
    skipping_identity_merges_preserves_every_raw_alias_update515]

def rawAliasWithoutIdentityMerges515 (s : Raw511) : RawAliasRepresentativeTable513 :=
  let tab := checkedHoistedRepresentativeTable515 (boundNames496 s) (boundGenerators496 s)
  let labels := indexedAliasAddressLookup514 (indexStableNatAssociation514 tab.addresses)
  let edges := (boundNames496 s).eraseDups.map (fun a => (a,labels a)) ++
    visibleVariablePairs496 (allRawRows496 s)
  collectNontrivialRawAliasMerges515 (rawAliasActualNames513 s) edges

theorem the_raw_alias_table_without_identity_merges_equals_the_original_ordered_table515 (s : Raw511) :
    rawAliasWithoutIdentityMerges515 s = sparseOriginalRawAliasTable514 s := by
  simp only [rawAliasWithoutIdentityMerges515, skipping_raw_identity_updates_preserves_the_entire_fold_table515]
  exact hoisted_raw_alias_table_is_the_same_original_ordered_table515 s

def discoverWithoutIdentityMerges515 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let raw := rawAliasWithoutIdentityMerges515 s
  let labels := indexedAliasAddressLookup514 (indexStableNatAssociation514 raw.addresses)
  let adj := shapeOwnerAdjacency514 s labels
  discoverC415ThroughExactOldRawCallback513 p (rawSiteWithFastVisited514 s labels adj)
    (fun n =>
      (fast_membership_and_reached_only_scan_preserve_the_exact_raw_shape_decision514 s labels n).trans
      ((indexing_shapes_and_the_guard_keeps_the_entire_original_raw_site_bit514 s labels n).trans
        (raw_structural_worklist_keeps_exactly_the_original_raw_site_cycle_bit514 s
          (fun a b => labels a == labels b)
          ((tree_indexed_raw_alias_graph_is_the_original_unindexed_label_read514 raw).trans
            (by dsimp only [raw]
                rw [the_raw_alias_table_without_identity_merges_equals_the_original_ordered_table515]
                exact merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact514 s)) n)))

theorem no_op_alias_merges_are_not_needed_for_the_exact_dependent_original_selection515 (p : Problem) :
    discoverWithoutIdentityMerges515 p = discoverUsingHoistedTables515 p := by
  rw [hoisting_raw_tables_keeps_the_same_dependent_original_selection515,
    indexed_raw_preflight_preserves_every_dependent_source_selection515,
    indexed_visited_raw_preflight_keeps_the_exact_original_dependent_selection514]
  exact any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

def computeFinalSharedDagC415Packet515 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverWithoutIdentityMerges515 p).bind (prepareHoistedDagAt515 p)

theorem final_shared_DAG_preserves_every_C415_wire_and_rejection515 (p : Problem) :
    computeFinalSharedDagC415Packet515 p = computeFastIndexedVisitsC415Packet514 p := by
  rw [← explicitly_hoisting_tables_preserves_every_C415_wire_and_rejection515]
  simp only [computeFinalSharedDagC415Packet515,computeHoistedDagC415Packet515,
    no_op_alias_merges_are_not_needed_for_the_exact_dependent_original_selection515]

theorem every_final_shared_DAG_packet_replays_to_the_same_original_source_and_where515
    (p : Problem) (w : CompactSparseC415Packet511) (made : computeFinalSharedDagC415Packet515 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  apply every_final_visited_index_emission_replays_to_the_same_original_where514
  rw [← final_shared_DAG_preserves_every_C415_wire_and_rejection515]
  exact made

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
