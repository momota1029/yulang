import Yulang.GeneralDeclarativeI65I74G07ClassRankMemo514

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414.FiniteClosure496 (lookup)

theorem the_mixed_component_labels_preserve_every_trimmed_rank_input514 (s : Raw511) :
    ∀ a, sameDirectedClass513 (fullSccMixedDirectedRows514 s).read
      a ((fullSccMixedDirectedRows514 s).labels.lookup a) = true := by
  intro a
  rw [full_scc_cached_mixed_rows_read_the_unmodified_historical_strict_bounds514]
  exact every_scc_representative_is_in_the_same_original_component514
    (mixedBoundPool512 s) (mixedBoundEdges512 s)
    (every_original_mixed_bound_edge_stays_within_its_computed_pool512 s) a

private theorem using_exact_component_memos_does_not_change_any_requested_shape_rank514
    (s t : Raw511) (anchor site : Nat) :
    deriveWithClassCachedRank514 s (singleSiteShapeRankView514 t (fullSccMixedDirectedRows514 t).read anchor site)
      (fullSccMixedDirectedRows514 t).labels.lookup site =
    deriveUsingOriginalTables512 s (singleSiteShapeRankView514 t (fullSccMixedDirectedRows514 t).read anchor site) site := by
  apply class_memoized_site_ranking_equals_the_old_sparse_output_when_labels_are_exact514
  · change DirectedTransitive513 (fullSccMixedDirectedRows514 t).read
    rw [full_scc_cached_mixed_rows_read_the_unmodified_historical_strict_bounds514]
    exact finite_nonempty_directed_closure_is_transitive513 _ _
      (every_original_mixed_bound_edge_stays_within_its_computed_pool512 t)
  · exact the_mixed_component_labels_preserve_every_trimmed_rank_input514 t

def prepareClassMemoC415At514 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let table := fullSccMixedDirectedRows514 actual
  let d := fun a b => table.read a b
  let label := fun n => table.labels.lookup n
  let rank := fun n => deriveWithClassCachedRank514 s (singleSiteShapeRankView514 actual d v.rows.root n) label n
  let root ← rank v.rows.root
  let integer ← rank v.rows.intSlot
  let residual ← rank v.rows.residual
  let string ← rank v.rows.strSlot
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩

theorem rank_class_memoization_preserves_every_prepared_packet_before_the_guard514
    (p : Problem) (v : VerifiedClosed p) :
    prepareClassMemoC415At514 p v = prepareFusedStructuralC415At514 p v := by
  simp only [prepareClassMemoC415At514,prepareFusedStructuralC415At514,
    using_exact_component_memos_does_not_change_any_requested_shape_rank514]

def computeClassMemoC415Packet514 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverC415WithRawStructuralWorklist514 p).bind (prepareClassMemoC415At514 p)

theorem class_memoized_C415_producer_returns_every_exact_guarded_result514 (p : Problem) :
    computeClassMemoC415Packet514 p = computeDirectStructuralC415Packet514 p := by
  have same : prepareClassMemoC415At514 p = prepareFusedStructuralC415At514 p :=
    funext (rank_class_memoization_preserves_every_prepared_packet_before_the_guard514 p)
  rw [computeClassMemoC415Packet514,same,← computeFusedStructuralC415Packet514,
    the_fused_worklist_producer_preserves_the_entire_guarded_option514]

theorem every_memoized_rank_wire_replays_to_its_exact_original_source514
    (p : Problem) (w : CompactSparseC415Packet511) (made : computeClassMemoC415Packet514 p = some w) :
    ∃ v, discoverC415WithRawStructuralWorklist514 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  apply every_fused_worklist_emission_replays_to_its_exact_independent_original_where514
  rw [the_fused_worklist_producer_preserves_the_entire_guarded_option514,
    ← class_memoized_C415_producer_returns_every_exact_guarded_result514]
  exact made

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
