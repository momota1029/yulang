import Yulang.GeneralDeclarativeI65I74G07SharedWordsC415Packet515
import Yulang.GeneralDeclarativeI65I74G07IndexedPalette515
import Yulang.GeneralDeclarativeI65I74G07IndexedSccPivots515

set_option maxHeartbeats 15000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414 (allRawRows496 boundNames496 boundGenerators496 visibleVariablePairs496)

def indexedRawAliasSeeds515 (s : Raw511) : List (Nat × Nat) :=
  let tab := fullIndexedSccRepresentativeTable515 (boundNames496 s) (boundGenerators496 s)
  let labels := indexedAliasAddressLookup514 (indexStableNatAssociation514 tab.addresses)
  (boundNames496 s).eraseDups.map (fun a => (a,labels a)) ++
    visibleVariablePairs496 (allRawRows496 s)

theorem indexing_raw_SCC_labels_preserves_the_literal_alias_edges_in_order515 (s : Raw511) :
    indexedRawAliasSeeds515 s = sparseOriginalRawAliasEdges514 s := by
  simp only [indexedRawAliasSeeds515,sparseOriginalRawAliasEdges514,fullRawSCCBounds514,
    indexed_alias_address_lookup_keeps_the_old_inactive_and_active_value514,
    indexing_SCC_pivots_preserves_even_the_original_ordered_representative_table515]

def rawIndexedAliasTable515 (s : Raw511) : RawAliasRepresentativeTable513 :=
  collectAliasClassesFromEdges513 (rawAliasActualNames513 s) (indexedRawAliasSeeds515 s)

theorem raw_indexed_alias_table_is_the_same_ordered_original_table515 (s : Raw511) :
    rawIndexedAliasTable515 s = sparseOriginalRawAliasTable514 s := by
  simp only [rawIndexedAliasTable515,sparseOriginalRawAliasTable514,
    indexing_raw_SCC_labels_preserves_the_literal_alias_edges_in_order515]

def discoverWithIndexedPivots515 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let raw := rawIndexedAliasTable515 s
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
                rw [raw_indexed_alias_table_is_the_same_ordered_original_table515]
                exact merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact514 s)) n)))

theorem indexed_raw_preflight_preserves_every_dependent_source_selection515 (p : Problem) :
    discoverWithIndexedPivots515 p = discoverC415WithFastIndexedVisits514 p := by
  rw [indexed_visited_raw_preflight_keeps_the_exact_original_dependent_selection514]
  exact any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

def indexedPaletteSite515 (s snapshot : Raw511) (data : ReverseSccAdjacency514)
    (adj : DirectedAdjacencyIndex514) (base sites : List Nat) (words : RankWordIndex515)
    (anchor site : Nat) : Option SparseOldEscape511 :=
  let alias := exactClassAliasBit514 data
  let pool := originalMixedStructuralPool512 snapshot anchor
  let seen := fastStrictCallback514 pool (rootIndexedShapeChildren514 adj data.label) site
  let reaches := fun n => reachedAnyLiteral514 seen (fun last => alias last n)
  if reaches site then none
  else
    let order := originalNamesInHistoricalOrder512 s site
    let position := positionInRankOrder515 base site
    let ranks := readPacketRankWordOnce515 data base sites words site position
    let scores := indexedHistoricalScores515 order data.label ranks
    let side := fun n => if alias site n then 0 else if reaches n then 1 else 2
    some (sparseHistoricalCandidateWithIndexedPalette515 scores side)

theorem exact_indexed_palette_preserves_each_site_option515 (s snapshot : Raw511) (data : ReverseSccAdjacency514)
    (adj : DirectedAdjacencyIndex514) (base sites : List Nat) (words : RankWordIndex515)
    (anchor site : Nat) :
    indexedPaletteSite515 s snapshot data adj base sites words anchor site =
      deriveWithRankWordSummary515 s snapshot data adj base sites words anchor site := by
  simp only [indexedPaletteSite515,deriveWithRankWordSummary515,
    indexed_ascending_numbers_and_first_colours_preserve_every_sparse_packet515]

def indexedHistoricalReverseAdjacency515 (s : Raw511) : ReverseSccAdjacency514 :=
  indexedReverseSccAdjacency515 (mixedBoundPool512 s) (mixedBoundEdges512 s)

theorem indexed_historical_reverse_adjacency_keeps_the_entire_original_record515 (s : Raw511) :
    indexedHistoricalReverseAdjacency515 s = historicalReverseAdjacency514 s :=
  fast_indexed_SCC_reverse_adjacency_is_exactly_the_old_full_record515 _ _

def prepareIndexedSharedAt515 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let data := indexedHistoricalReverseAdjacency515 actual
  let adj := shapeOwnerAdjacency514 actual data.label
  let sites := [v.rows.root,v.rows.intSlot,v.rows.residual,v.rows.strSlot]
  let base := (historicalRawNameStream515 s).eraseDups
  let tab := summarizeAllPacketRanks515 data base sites
  let rank := indexedPaletteSite515 s actual data adj base sites tab v.rows.root
  let root ← rank v.rows.root
  let integer ← rank v.rows.intSlot
  let residual ← rank v.rows.residual
  let string ← rank v.rows.strSlot
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩

theorem combined_indexes_preserve_every_prepared_wire515 (p : Problem) (v : VerifiedClosed p) :
    prepareIndexedSharedAt515 p v = prepareSharedWordsAt515 p v := by
  simp only [prepareIndexedSharedAt515,prepareSharedWordsAt515,
    indexed_historical_reverse_adjacency_keeps_the_entire_original_record515,
    exact_indexed_palette_preserves_each_site_option515]

def computeIndexedSharedC415Packet515 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverWithIndexedPivots515 p).bind (prepareIndexedSharedAt515 p)

theorem fully_indexed_shared_words_keep_every_complete_wire_and_rejection515 (p : Problem) :
    computeIndexedSharedC415Packet515 p = computeFastIndexedVisitsC415Packet514 p := by
  rw [← sharing_rank_words_keeps_every_complete_C415_wire_and_rejection515]
  have prep := funext (combined_indexes_preserve_every_prepared_wire515 p)
  simp only [computeIndexedSharedC415Packet515,computeSharedWordsC415Packet515,
    indexed_raw_preflight_preserves_every_dependent_source_selection515,prep]

theorem the_fully_indexed_packet_replays_to_the_same_original_source_and_where515
    (p : Problem) (w : CompactSparseC415Packet511) (h : computeIndexedSharedC415Packet515 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  apply every_final_visited_index_emission_replays_to_the_same_original_where514
  rw [← fully_indexed_shared_words_keep_every_complete_wire_and_rejection515]
  exact h

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
