import Yulang.GeneralDeclarativeI65I74G07DirectStructuralC415Packet514
import Yulang.GeneralDeclarativeI65I74G07TypedDirectedFamilies514
import Yulang.GeneralDeclarativeI65I74G07FusedVerifiedOriginalC415512

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)

def prepareFusedStructuralC415At514 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let table := fullSccMixedDirectedRows514 actual
  let d := fun a b => table.read a b
  let root ← deriveUsingOriginalTables512 s (singleSiteShapeRankView514 actual d v.rows.root v.rows.root) v.rows.root
  let integer ← deriveUsingOriginalTables512 s (singleSiteShapeRankView514 actual d v.rows.root v.rows.intSlot) v.rows.intSlot
  let residual ← deriveUsingOriginalTables512 s (singleSiteShapeRankView514 actual d v.rows.root v.rows.residual) v.rows.residual
  let string ← deriveUsingOriginalTables512 s (singleSiteShapeRankView514 actual d v.rows.root v.rows.strSlot) v.rows.strSlot
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩

def computeFusedStructuralC415Packet514 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverC415WithRawStructuralWorklist514 p).bind (prepareFusedStructuralC415At514 p)

theorem the_worklist_preparation_is_the_independent_original_preparation_before_the_guard514
    (p : Problem) (v : VerifiedClosed p) :
    prepareFusedStructuralC415At514 p v = prepareFusedOriginalC415At512 p v := by
  have row (s : Raw511) (root site : Nat) :
      deriveUsingOriginalTables512 s
        (fullSccHistoricalRankTables514 (trimmableGraphRelationships512 s) root) site =
      deriveUsingOriginalTables512 s (buildMaterializedOriginalTables512 s root).read site := by
    rw [the_full_scc_historical_rank_tables_are_exactly_the_prior_tables_on_every_anchor514,
      both_precontracted_rank_reads_are_the_original_historical_tables513]
    exact lifting_trimmed_tables_keeps_the_whole_wire_because_name_order_is_still_original512 s root site
  simp only [prepareFusedStructuralC415At514,prepareFusedOriginalC415At512,
    single_site_on_trimmed_directed_keeps_the_old_packet_row514,row]

theorem the_unguarded_worklist_candidate_equals_the_old_independent_fused_candidate514 (p : Problem) :
    computeFusedStructuralC415Packet514 p = computeFusedVerifiedOriginalC415Packet512 p := by
  have prepared : prepareFusedStructuralC415At514 p = prepareFusedOriginalC415At512 p :=
    funext (the_worklist_preparation_is_the_independent_original_preparation_before_the_guard514 p)
  simp only [computeFusedStructuralC415Packet514,computeFusedVerifiedOriginalC415Packet512,
    raw_worklist_discovery_keeps_exactly_the_dependent_original_C415_occurrence514,prepared]

theorem the_fused_worklist_producer_preserves_the_entire_guarded_option514 (p : Problem) :
    computeFusedStructuralC415Packet514 p = computeDirectStructuralC415Packet514 p := by
  calc
    _ = computeFusedVerifiedOriginalC415Packet512 p :=
      the_unguarded_worklist_candidate_equals_the_old_independent_fused_candidate514 p
    _ = computeMaterializedOriginalC415Packet512 p :=
      the_proved_fused_producer_returns_exactly_the_same_wire_and_rejection_as_the_guarded_one512 p
    _ = computeDirectStructuralC415Packet514 p := by
      rw [strict_structural_worklists_keep_every_exact_guarded_C415_packet514,
        the_full_scc_cached_C415_producer_keeps_every_dual_materialized_result514,
        materializing_both_distinct_graphs_keeps_every_wire_and_every_rejection512,
        materialized_original_producer_equals_the_entire_previous_sparse_wire512]

theorem every_fused_worklist_emission_replays_to_its_exact_independent_original_where514
    (p : Problem) (w : CompactSparseC415Packet511)
    (made : computeFusedStructuralC415Packet514 p = some w) :
    ∃ v, discoverC415WithRawStructuralWorklist514 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  have source := raw_worklist_discovery_keeps_exactly_the_dependent_original_C415_occurrence514 p
  rw [source]
  have original : computeFusedVerifiedOriginalC415Packet512 p = some w :=
    (the_unguarded_worklist_candidate_equals_the_old_independent_fused_candidate514 p).symm.trans made
  exact the_fused_producer_only_returns_an_independently_discovered_original_verified_object512 p w original

namespace LegacyFixture511

theorem fused_worklists_accept_the_actual_asymmetric_authored_where_without_a_new_selection514 :
    ((authoredTwoRingsC415514 1).bind fun p =>
      ((computeFusedStructuralC415Packet514 p).bind (replaySparseC415Direct511 p)).map fun v =>
        (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
          v.parent.candidate.ordinal,v.child.candidate.ordinal)) = some (3,[[61,0]],0,1) :=
  by decide +kernel

theorem fused_worklists_preserve_both_the_actual_raw_cycle_and_duplicate_split_rejections514 :
    ((build [parent,child] {ordinary with equations := ordinary.equations ++ [⟨0,.variant 33 (.variable 0)⟩]}).bind
      computeFusedStructuralC415Packet514).isSome = false ∧
    ((build [parent,child] {ordinary with equations := ordinary.equations ++ [splitRow]}).bind
      computeFusedStructuralC415Packet514).isSome = false := by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
