import Yulang.GeneralDeclarativeI65I74G07RankOnDemandHistoricalEscape514
import Yulang.GeneralDeclarativeI65I74G07TypedDirectedFamilies514

set_option maxHeartbeats 27000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)

def prepareC415OnDemandDirectedAt514 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let table := historicalReverseAdjacency514 actual
  let rank := deriveOnDemandHistoricalEscape514 s actual table v.rows.root
  let root ← rank v.rows.root
  let integer ← rank v.rows.intSlot
  let residual ← rank v.rows.residual
  let string ← rank v.rows.strSlot
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩

theorem the_no_global_reach_cache_preparation_preserves_the_entire_independent_packet514
    (p : Problem) (v : VerifiedClosed p) :
    prepareC415OnDemandDirectedAt514 p v = prepareFusedStructuralC415At514 p v := by
  simp only [prepareC415OnDemandDirectedAt514,prepareFusedStructuralC415At514,
    demand_only_rank_and_class_aliasing_preserve_every_exact_historical_escape514,
    full_scc_cached_mixed_rows_read_the_unmodified_historical_strict_bounds514]

def computeC415OnDemandDirected514 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverC415WithIndexedReads514 p).bind (prepareC415OnDemandDirectedAt514 p)

theorem the_no_global_reach_cache_producer_keeps_every_packet_and_rejection514 (p : Problem) :
    computeC415OnDemandDirected514 p = computeIndexedC415Packet514 p := by
  have same : prepareC415OnDemandDirectedAt514 p = prepareIndexedC415At514 p :=
    funext (fun v => (the_no_global_reach_cache_preparation_preserves_the_entire_independent_packet514 p v).trans
      ((indexing_repeated_rank_reads_keeps_every_prepared_packet514 p v).trans
        (rank_class_memoization_preserves_every_prepared_packet_before_the_guard514 p v)).symm)
  rw [computeC415OnDemandDirected514,computeIndexedC415Packet514,same]

theorem the_no_global_reach_cache_result_replays_to_the_exact_entry_and_where514
    (p : Problem) (w : CompactSparseC415Packet511) (made : computeC415OnDemandDirected514 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v :=
  every_tree_indexed_packet_has_the_independent_original_verified_replay514 p w
    ((the_no_global_reach_cache_producer_keeps_every_packet_and_rejection514 p).symm.trans made)

namespace LegacyFixture511

theorem the_on_demand_worklist_replays_the_same_real_where_in_two_rings_and_one_way_chain514 :
    ((authoredTwoRingsC415514 2).bind fun p =>
      ((computeC415OnDemandDirected514 p).bind (replaySparseC415Direct511 p)).map fun v =>
        (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
          v.parent.candidate.ordinal,v.child.candidate.ordinal)) = some (3,[[61,0]],0,1) ∧
    ((authoredLiteralChainC415514 4).bind fun p =>
      ((computeC415OnDemandDirected514 p).bind (replaySparseC415Direct511 p)).map fun v =>
        (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
          v.parent.candidate.ordinal,v.child.candidate.ordinal)) = some (3,[[61,0]],0,1) :=
  by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
