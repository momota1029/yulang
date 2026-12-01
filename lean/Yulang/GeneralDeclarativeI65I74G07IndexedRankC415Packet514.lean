import Yulang.GeneralDeclarativeI65I74G07ExactFiniteAssocIndex514

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414.FiniteClosure496 (Graph)

structure IndexedSccDirectedRead514 where
  labels : Std.TreeMap Nat Nat
  reach : Std.TreeMap Nat (Std.TreeMap Nat Unit)

def indexFullSccRead514 (data : SccDirectedReachRows514) : IndexedSccDirectedRead514 :=
  ⟨indexStableNatAssociation514 data.labels.addresses,indexedStrictTargetsBySource514 data.rows⟩

def IndexedSccDirectedRead514.label (table : IndexedSccDirectedRead514) : Nat → Nat :=
  indexedAliasAddressLookup514 table.labels

def IndexedSccDirectedRead514.read (table : IndexedSccDirectedRead514) : Graph :=
  fun a b => indexedStrictReach514 table.reach (table.label a) (table.label b)

theorem indexing_the_full_scc_view_changes_neither_any_label_nor_any_strict_bit514
    (d : SccDirectedReachRows514) :
    (indexFullSccRead514 d).label = d.labels.lookup ∧ (indexFullSccRead514 d).read = d.read := by
  have tags : (indexFullSccRead514 d).label = d.labels.lookup :=
    indexed_alias_address_lookup_keeps_the_old_inactive_and_active_value514 d.labels
  refine ⟨tags,?_⟩
  funext a b
  change indexedStrictReach514 (indexedStrictTargetsBySource514 d.rows)
    ((indexFullSccRead514 d).label a) ((indexFullSccRead514 d).label b) = _
  rw [tags,the_indexed_row_and_target_bits_read_exactly_the_same_strict_cache514]
  rfl

def indexedRawAliasGraph514 (t : RawAliasRepresentativeTable513) : Graph :=
  let tab := indexStableNatAssociation514 t.addresses
  let label := indexedAliasAddressLookup514 tab
  fun a b => label a == label b

theorem tree_indexed_raw_alias_graph_is_the_original_unindexed_label_read514
    (t : RawAliasRepresentativeTable513) :
    indexedRawAliasGraph514 t = rawAliasRepresentativeBit513 t := by
  simp only [indexedRawAliasGraph514,indexed_alias_address_lookup_keeps_the_old_inactive_and_active_value514]
  rfl

def discoverC415WithIndexedReads514 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let raw := sparseOriginalRawAliasTable514 s
  let alias := indexedRawAliasGraph514 raw
  discoverC415ThroughExactOldRawCallback513 p (originalRawStructuralWorklistBit514 s alias)
    (fun n => raw_structural_worklist_keeps_exactly_the_original_raw_site_cycle_bit514 s alias
      ((tree_indexed_raw_alias_graph_is_the_original_unindexed_label_read514 raw).trans
        (merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact514 s)) n)

theorem tree_indexed_reads_preserve_the_entire_original_dependent_C415_discovery514 (p : Problem) :
    discoverC415WithIndexedReads514 p = discoverOldClosedSelection511 p :=
  any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

def prepareIndexedC415At514 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let table := fullSccMixedDirectedRows514 actual
  let indexed := indexFullSccRead514 table
  let d := fun a b => indexed.read a b
  let label := fun n => indexed.label n
  let rank := fun n => deriveWithClassCachedRank514 s (singleSiteShapeRankView514 actual d v.rows.root n) label n
  let root ← rank v.rows.root
  let integer ← rank v.rows.intSlot
  let residual ← rank v.rows.residual
  let string ← rank v.rows.strSlot
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩


theorem indexing_repeated_rank_reads_keeps_every_prepared_packet514 (p : Problem) (v : VerifiedClosed p) :
    prepareIndexedC415At514 p v = prepareClassMemoC415At514 p v := by
  simp only [prepareIndexedC415At514,prepareClassMemoC415At514,
    (indexing_the_full_scc_view_changes_neither_any_label_nor_any_strict_bit514 _).1,
    (indexing_the_full_scc_view_changes_neither_any_label_nor_any_strict_bit514 _).2]

def computeIndexedC415Packet514 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverC415WithIndexedReads514 p).bind (prepareIndexedC415At514 p)

theorem the_indexed_C415_candidate_keeps_every_entire_guarded_packet_and_rejection514 (p : Problem) :
    computeIndexedC415Packet514 p = computeDirectStructuralC415Packet514 p := by
  have prepare : prepareIndexedC415At514 p = prepareClassMemoC415At514 p :=
    funext (indexing_repeated_rank_reads_keeps_every_prepared_packet514 p)
  rw [← class_memoized_C415_producer_returns_every_exact_guarded_result514]
  simp only [computeIndexedC415Packet514,computeClassMemoC415Packet514,prepare,
    tree_indexed_reads_preserve_the_entire_original_dependent_C415_discovery514,
    raw_worklist_discovery_keeps_exactly_the_dependent_original_C415_occurrence514]

theorem every_tree_indexed_packet_has_the_independent_original_verified_replay514
    (p : Problem) (w : CompactSparseC415Packet511) (made : computeIndexedC415Packet514 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  rw [the_indexed_C415_candidate_keeps_every_entire_guarded_packet_and_rejection514,
    ← the_fused_worklist_producer_preserves_the_entire_guarded_option514] at made
  rw [← raw_worklist_discovery_keeps_exactly_the_dependent_original_C415_occurrence514]
  exact every_fused_worklist_emission_replays_to_its_exact_independent_original_where514 p w made

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
