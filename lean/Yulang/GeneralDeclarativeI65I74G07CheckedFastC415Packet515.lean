import Yulang.GeneralDeclarativeI65I74G07VerifiedSingletonScc515
import Yulang.GeneralDeclarativeI65I74G07GuardBeforeSharedRank515
import Yulang.GeneralDeclarativeI65I74G07SparseWordContributions515

set_option maxHeartbeats 15000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414 (allRawRows496 boundNames496 boundGenerators496 visibleVariablePairs496 bound_graph_is_contained496)

def checkedRawAliasSeeds515 (s : Raw511) : List (Nat × Nat) :=
  let tab := checkedPivotRepresentativeTable515 (boundNames496 s) (boundGenerators496 s)
  let labels := indexedAliasAddressLookup514 (indexStableNatAssociation514 tab.addresses)
  (boundNames496 s).eraseDups.map (fun a => (a,labels a)) ++
    visibleVariablePairs496 (allRawRows496 s)

theorem checked_acyclic_raw_shortcut_keeps_every_literal_alias_seed515 (s : Raw511) :
    checkedRawAliasSeeds515 s = indexedRawAliasSeeds515 s := by
  unfold checkedRawAliasSeeds515 indexedRawAliasSeeds515
  dsimp only
  rw [verified_acyclic_shortcut_has_an_exact_general_SCC_fallback515 _ _ (bound_graph_is_contained496 s),
    indexing_SCC_pivots_preserves_even_the_original_ordered_representative_table515]

def checkedRawAliasTable515 (s : Raw511) : RawAliasRepresentativeTable513 :=
  collectAliasClassesFromEdges513 (rawAliasActualNames513 s) (checkedRawAliasSeeds515 s)

theorem checked_raw_alias_table_is_still_the_same_ordered_original_table515 (s : Raw511) :
    checkedRawAliasTable515 s = sparseOriginalRawAliasTable514 s := by
  simp only [checkedRawAliasTable515,sparseOriginalRawAliasTable514,
    checked_acyclic_raw_shortcut_keeps_every_literal_alias_seed515,
    indexing_raw_SCC_labels_preserves_the_literal_alias_edges_in_order515]

def discoverWithCheckedPivots515 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let raw := checkedRawAliasTable515 s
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
                rw [checked_raw_alias_table_is_still_the_same_ordered_original_table515]
                exact merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact514 s)) n)))

theorem raw_discovery_after_acyclic_certification_is_the_same_dependent_selection515 (p : Problem) :
    discoverWithCheckedPivots515 p = discoverWithIndexedPivots515 p := by
  rw [indexed_raw_preflight_preserves_every_dependent_source_selection515,
    indexed_visited_raw_preflight_keeps_the_exact_original_dependent_selection514]
  exact any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

def checkedHistoricalReverseAdjacency515 (s : Raw511) : ReverseSccAdjacency514 :=
  let pool := mixedBoundPool512 s
  let edges := mixedBoundEdges512 s
  let tab := checkedPivotRepresentativeTable515 pool edges
  let labels := indexStableNatAssociation514 tab.addresses
  let f := indexedAliasAddressLookup514 labels
  let keys := (pool.map f).eraseDups
  let quotient := renameDirectedSeeds513 f edges
  ⟨labels,keys,collectLiteralNeighbors514 (reversedStrictSeed514 quotient)⟩

theorem checked_acyclic_mixed_shortcut_keeps_the_entire_historical_reverse_record515 (s : Raw511) :
    checkedHistoricalReverseAdjacency515 s = indexedHistoricalReverseAdjacency515 s := by
  simp only [checkedHistoricalReverseAdjacency515,indexedHistoricalReverseAdjacency515,
    indexedReverseSccAdjacency515,
    verified_acyclic_shortcut_has_an_exact_general_SCC_fallback515 _ _
      (every_original_mixed_bound_edge_stays_within_its_computed_pool512 s),
    indexing_SCC_pivots_preserves_even_the_original_ordered_representative_table515]

def computeCheckedFastC415Packet515 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverWithCheckedPivots515 p).bind
    (prepareGuardedSharedAt515 checkedHistoricalReverseAdjacency515 summarizeAllPacketRanks515 p)

theorem the_checked_guard_first_path_keeps_every_packet_and_rejection515 (p : Problem) :
    computeCheckedFastC415Packet515 p = computeFastIndexedVisitsC415Packet514 p := by
  rw [← fully_indexed_shared_words_keep_every_complete_wire_and_rejection515,
    ← guard_first_preserves_the_entire_accepted_or_rejected_packet515]
  simp only [computeCheckedFastC415Packet515,computeGuardedSharedC415Packet515,
    raw_discovery_after_acyclic_certification_is_the_same_dependent_selection515]
  rw [show checkedHistoricalReverseAdjacency515 = indexedHistoricalReverseAdjacency515 from
    funext checked_acyclic_mixed_shortcut_keeps_the_entire_historical_reverse_record515]

def computeCheckedSparseC415Packet515 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverWithCheckedPivots515 p).bind
    (prepareGuardedSharedAt515 checkedHistoricalReverseAdjacency515 summarizeAllPacketRanksSparse515 p)

theorem sparse_or_dense_shared_word_build_produces_exactly_the_same_C415_option515 (p : Problem) :
    computeCheckedSparseC415Packet515 p = computeCheckedFastC415Packet515 p := by
  have cache : summarizeAllPacketRanksSparse515 = summarizeAllPacketRanks515 :=
    funext fun d => funext fun base => funext fun sites =>
      only_visiting_reached_class_words_keeps_the_complete_packet_rank_index515 d base sites
  simp only [computeCheckedSparseC415Packet515,computeCheckedFastC415Packet515,cache]

theorem every_checked_fast_wire_replays_to_the_independent_original_source_and_where515
    (p : Problem) (w : CompactSparseC415Packet511) (h : computeCheckedFastC415Packet515 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  apply every_final_visited_index_emission_replays_to_the_same_original_where514
  rw [← the_checked_guard_first_path_keeps_every_packet_and_rejection515]
  exact h

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
