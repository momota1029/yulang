import Yulang.GeneralDeclarativeI65I74G07HoistedDagTables515

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414 (allRawRows496 boundNames496 boundGenerators496 visibleVariablePairs496)

def hoistedRawAliasTable515 (s : Raw511) : RawAliasRepresentativeTable513 :=
  let tab := checkedHoistedRepresentativeTable515 (boundNames496 s) (boundGenerators496 s)
  let labels := indexedAliasAddressLookup514 (indexStableNatAssociation514 tab.addresses)
  let edges := (boundNames496 s).eraseDups.map (fun a => (a,labels a)) ++
    visibleVariablePairs496 (allRawRows496 s)
  collectAliasClassesFromEdges513 (rawAliasActualNames513 s) edges

theorem hoisted_raw_alias_table_is_the_same_original_ordered_table515 (s : Raw511) :
    hoistedRawAliasTable515 s = sparseOriginalRawAliasTable514 s := by
  rw [← checked_raw_alias_table_is_still_the_same_ordered_original_table515]
  rfl

def discoverUsingHoistedTables515 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let raw := hoistedRawAliasTable515 s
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
                rw [hoisted_raw_alias_table_is_the_same_original_ordered_table515]
                exact merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact514 s)) n)))

theorem hoisting_raw_tables_keeps_the_same_dependent_original_selection515 (p : Problem) :
    discoverUsingHoistedTables515 p = discoverWithIndexedPivots515 p := by
  rw [indexed_raw_preflight_preserves_every_dependent_source_selection515,
    indexed_visited_raw_preflight_keeps_the_exact_original_dependent_selection514]
  exact any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

def hoistedHistoricalReverseAdjacency515 (s : Raw511) : ReverseSccAdjacency514 :=
  let pool := mixedBoundPool512 s
  let edges := mixedBoundEdges512 s
  let tab := checkedHoistedRepresentativeTable515 pool edges
  let labels := indexStableNatAssociation514 tab.addresses
  let f := indexedAliasAddressLookup514 labels
  let keys := (pool.map f).eraseDups
  let quotient := renameDirectedSeeds513 f edges
  ⟨labels,keys,collectLiteralNeighbors514 (reversedStrictSeed514 quotient)⟩

theorem hoisting_historical_tables_keeps_the_exact_original_graph_record515 (s : Raw511) :
    hoistedHistoricalReverseAdjacency515 s = indexedHistoricalReverseAdjacency515 s :=
  (show hoistedHistoricalReverseAdjacency515 s = checkedHistoricalReverseAdjacency515 s from rfl).trans
    (checked_acyclic_mixed_shortcut_keeps_the_entire_historical_reverse_record515 s)

def prepareHoistedDagAt515 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 :=
  let actual := trimmableGraphRelationships512 p.state.core.current.ordinary
  prepareGuardedSharedAt515 hoistedHistoricalReverseAdjacency515
    (fun d base sites => summarizePacketRanksViaHoistedDag515 d
      (renameDirectedSeeds513 d.label (mixedBoundEdges512 actual)) base sites) p v

theorem explicitly_hoisted_tables_keep_every_prepared_original_wire515 (p : Problem) (v : VerifiedClosed p) :
    prepareHoistedDagAt515 p v = prepareDagRankAt515 p v := by
  have graph : hoistedHistoricalReverseAdjacency515 = indexedHistoricalReverseAdjacency515 :=
    funext hoisting_historical_tables_keeps_the_exact_original_graph_record515
  simp only [prepareHoistedDagAt515,prepareDagRankAt515,graph,
    hoisting_executable_tables_keeps_the_entire_exact_actual_summary515]

def computeHoistedDagC415Packet515 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverUsingHoistedTables515 p).bind (prepareHoistedDagAt515 p)

theorem explicitly_hoisting_tables_preserves_every_C415_wire_and_rejection515 (p : Problem) :
    computeHoistedDagC415Packet515 p = computeFastIndexedVisitsC415Packet514 p := by
  rw [← verified_DAG_rank_keeps_every_wire_and_rejection515]
  have pre := funext (explicitly_hoisted_tables_keep_every_prepared_original_wire515 p)
  simp only [computeHoistedDagC415Packet515,computeVerifiedDagRankC415Packet515,
    hoisting_raw_tables_keeps_the_same_dependent_original_selection515,pre]

theorem every_hoisted_packet_replays_to_the_same_independent_original_source_and_where515
    (p : Problem) (w : CompactSparseC415Packet511) (made : computeHoistedDagC415Packet515 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  apply every_final_visited_index_emission_replays_to_the_same_original_where514
  rw [← explicitly_hoisting_tables_preserves_every_C415_wire_and_rejection515]
  exact made

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
