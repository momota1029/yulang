import Yulang.GeneralDeclarativeI65I74G07SingleSiteHistoricalRank514

set_option maxHeartbeats 24000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)

def discoverC415WithRawStructuralWorklist514 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let t := sparseOriginalRawAliasTable514 s
  let alias := rawAliasRepresentativeBit513 t
  discoverC415ThroughExactOldRawCallback513 p (originalRawStructuralWorklistBit514 s alias)
    (fun n => raw_structural_worklist_keeps_exactly_the_original_raw_site_cycle_bit514 s alias
      (merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact514 s) n)

theorem raw_worklist_discovery_keeps_exactly_the_dependent_original_C415_occurrence514 (p : Problem) :
    discoverC415WithRawStructuralWorklist514 p = discoverOldClosedSelection511 p :=
  any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

theorem single_site_on_trimmed_directed_keeps_the_old_packet_row514
    (s : Raw511) (root site : Nat) :
    deriveUsingOriginalTables512 s
      (singleSiteShapeRankView514 (trimmableGraphRelationships512 s)
        (fullSccMixedDirectedRows514 (trimmableGraphRelationships512 s)).read root site) site =
      deriveUsingOriginalTables512 s (fullSccHistoricalRankTables514 (trimmableGraphRelationships512 s) root) site := by
  let t := trimmableGraphRelationships512 s
  let d := (fullSccMixedDirectedRows514 t).read
  have exactD : d = mixedDirectedGraph512 t :=
    full_scc_cached_mixed_rows_read_the_unmodified_historical_strict_bounds514 t
  have full : fullSccHistoricalRankTables514 t root = sharedOriginalRankTables512 t root :=
    (the_full_scc_historical_rank_tables_are_exactly_the_prior_tables_on_every_anchor514 t root).trans
      ((both_precontracted_rank_reads_are_the_original_historical_tables513 t root).trans
        (reading_materialized_original_tables_is_exactly_reading_the_shared_graph512 t root))
  rw [full]
  exact sharing_unchanged_directed_bits_and_one_trace_row_suffices_for_the_requested_escape514 s _ _ site
    exactD rfl (a_single_historical_shape_worklist_reads_the_exact_requested_row514 t d exactD root site)

def computeDirectStructuralC415Packet514 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverC415WithRawStructuralWorklist514 p
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let table := fullSccMixedDirectedRows514 actual
  let d := fun a b => table.read a b
  let root ← deriveUsingOriginalTables512 s (singleSiteShapeRankView514 actual d v.rows.root v.rows.root) v.rows.root
  let integer ← deriveUsingOriginalTables512 s (singleSiteShapeRankView514 actual d v.rows.root v.rows.intSlot) v.rows.intSlot
  let residual ← deriveUsingOriginalTables512 s (singleSiteShapeRankView514 actual d v.rows.root v.rows.residual) v.rows.residual
  let string ← deriveUsingOriginalTables512 s (singleSiteShapeRankView514 actual d v.rows.root v.rows.strSlot) v.rows.strSlot
  let w : CompactSparseC415Packet511 :=
    ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩
  if (replaySparseC415Direct511 p w).isSome then some w else none



theorem strict_structural_worklists_keep_every_exact_guarded_C415_packet514 (p : Problem) :
    computeDirectStructuralC415Packet514 p = computeFullSccC415Packet514 p := by
  simp only [computeDirectStructuralC415Packet514,computeFullSccC415Packet514,
    raw_worklist_discovery_keeps_exactly_the_dependent_original_C415_occurrence514,
    full_scc_raw_reader_keeps_the_exact_dependent_original_where_selection514,
    single_site_on_trimmed_directed_keeps_the_old_packet_row514]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
