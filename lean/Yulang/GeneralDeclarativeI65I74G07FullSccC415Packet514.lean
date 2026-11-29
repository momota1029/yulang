import Yulang.GeneralDeclarativeI65I74G07DirectSccRawAliasSeeds514
import Yulang.GeneralDeclarativeI65I74G07CachedStrictReachRows514

set_option maxHeartbeats 25000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414.FiniteClosure496 (lookup)

def fullSccMixedDirectedRows514 (s : Raw511) : SccDirectedReachRows514 :=
  fullSCCCachedStrictRows514 (mixedBoundPool512 s) (mixedBoundEdges512 s)

theorem full_scc_cached_mixed_rows_read_the_unmodified_historical_strict_bounds514 (s : Raw511) :
    (fullSccMixedDirectedRows514 s).read = mixedDirectedGraph512 s :=
  full_scc_cached_reach_rows_keep_every_original_directed_bit514 _ _
    (every_original_mixed_bound_edge_stays_within_its_computed_pool512 s)

def fullSccHistoricalRankTables514 (s : Raw511) (anchor : Nat) : SharedOriginalRankTables512 :=
  let data := fullSccMixedDirectedRows514 s
  let d := fun a b => data.read a b
  let pool := originalMixedStructuralPool512 s anchor
  let traces := materializeClosedPairs512 pool (cachedMixedStructuralOn512 s d)
  ⟨d,pool,lookup traces⟩

theorem the_full_scc_historical_rank_tables_are_exactly_the_prior_tables_on_every_anchor514
    (s : Raw511) (anchor : Nat) :
    fullSccHistoricalRankTables514 s anchor = precontractedHistoricalRankTables513 s anchor := by
  rw [both_precontracted_rank_reads_are_the_original_historical_tables513,
    reading_materialized_original_tables_is_exactly_reading_the_shared_graph512]
  simp only [fullSccHistoricalRankTables514,sharedOriginalRankTables512,
    materializing_then_reading_expected_pair_data_is_exactly_the_old_closure512,
    full_scc_cached_mixed_rows_read_the_unmodified_historical_strict_bounds514]

def discoverC415WithFullSCCRaw514 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let t := sparseOriginalRawAliasTable514 s
  discoverC415ThroughExactOldRawCallback513 p (originalSiteWithRepresentativeTable513 s t)
    (fun n => the_original_raw_site_callback_only_depends_on_the_exact_old_alias_relation513 s
      (rawAliasRepresentativeBit513 t)
      (merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact514 s) n)

theorem full_scc_raw_reader_keeps_the_exact_dependent_original_where_selection514 (p : Problem) :
    discoverC415WithFullSCCRaw514 p = discoverOldClosedSelection511 p :=
  any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _
def computeFullSccC415Packet514 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverC415WithFullSCCRaw514 p
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let table := fullSccHistoricalRankTables514 (trimmableGraphRelationships512 s) v.rows.root
  let root ← deriveUsingOriginalTables512 s table v.rows.root
  let integer ← deriveUsingOriginalTables512 s table v.rows.intSlot
  let residual ← deriveUsingOriginalTables512 s table v.rows.residual
  let string ← deriveUsingOriginalTables512 s table v.rows.strSlot
  let w : CompactSparseC415Packet511 :=
    ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩
  if (replaySparseC415Direct511 p w).isSome then some w else none


theorem the_full_scc_cached_C415_producer_keeps_every_historical_wire_and_rejection514 (p : Problem) :
    computeFullSccC415Packet514 p = computeSparseRawSeedC415Packet513 p := by
  simp only [computeFullSccC415Packet514,computeSparseRawSeedC415Packet513,
    full_scc_raw_reader_keeps_the_exact_dependent_original_where_selection514,
    sparse_raw_seed_discovery_keeps_the_same_entire_dependent_original_occurrence513,
    the_full_scc_historical_rank_tables_are_exactly_the_prior_tables_on_every_anchor514]

theorem the_full_scc_cached_C415_producer_keeps_every_dual_materialized_result514 (p : Problem) :
    computeFullSccC415Packet514 p = computeDualMaterializedC415Packet512 p :=
  (the_full_scc_cached_C415_producer_keeps_every_historical_wire_and_rejection514 p).trans
    (sparse_raw_seed_and_quotient_bound_packet_is_the_entire_historical_C415_option513 p)

theorem full_scc_storage_never_erases_the_fixed_raw_false_mixed_true_control514 :
    originalSiteWithRepresentativeTable513 actualRegularRecordGap512
      (sparseOriginalRawAliasTable514 actualRegularRecordGap512) 0 = false ∧
      sharedNonemptyReachOn512
        (fullSccHistoricalRankTables514 actualRegularRecordGap512 0) 0 0 = true := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
