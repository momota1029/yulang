import Yulang.GeneralDeclarativeI65I74G07LiteralStructuralSuccessors514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained run)

def singleSiteShapeRankView514 (s : Raw511) (d : Graph) (anchor site : Nat) : SharedOriginalRankTables512 :=
  let pool := originalMixedStructuralPool512 s anchor
  let reached := strictSuccessorReach514 pool (literalShapeSuccessors514 s (cachedAliasOn512 d)) site
  ⟨d,pool,fun a b => (a == site) && reached.contains (some b)⟩

theorem a_single_historical_shape_worklist_reads_the_exact_requested_row514
    (s : Raw511) (d : Graph) (unchanged : d = mixedDirectedGraph512 s) (anchor site b : Nat) :
    (singleSiteShapeRankView514 s d anchor site).traces site b =
      (sharedOriginalRankTables512 s anchor).traces site b := by
  subst d
  have supported : Contained (cachedMixedStructuralOn512 s (mixedDirectedGraph512 s))
      (originalMixedStructuralPool512 s anchor) :=
    every_mixed_structural_edge_stays_in_the_finite_original_source_pool512 s anchor
  have read : (strictSuccessorReach514 (originalMixedStructuralPool512 s anchor)
        (literalShapeSuccessors514 s (cachedAliasOn512 (mixedDirectedGraph512 s))) site).contains (some b) =
        run (originalMixedStructuralPool512 s anchor)
          (cachedMixedStructuralOn512 s (mixedDirectedGraph512 s)) site b := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    exact for_any_exact_outgoing_callback_the_strict_worklist_reads_the_old_graph514 _ _ _
      supported (the_mixed_structure_callback_reads_the_historical_child_edges514 s _) site b
  simp only [singleSiteShapeRankView514,sharedOriginalRankTables512,beq_self_eq_true,Bool.true_and,read]

theorem sharing_unchanged_directed_bits_and_one_trace_row_suffices_for_the_requested_escape514
    (s : Raw511) (t u : SharedOriginalRankTables512) (site : Nat)
    (d : t.directed = u.directed) (p : t.pool = u.pool)
    (row : ∀ b, t.traces site b = u.traces site b) :
    deriveUsingOriginalTables512 s t site = deriveUsingOriginalTables512 s u site := by
  have reach (n : Nat) : sharedNonemptyReachOn512 t site n = sharedNonemptyReachOn512 u site n := by
    simp only [sharedNonemptyReachOn512,d,p,row]
  have side : sharedEscapeSideOn512 t site = sharedEscapeSideOn512 u site := by
    funext n
    simp only [sharedEscapeSideOn512,d,reach]
  have rank : rankSignatureOn512 (originalNamesInHistoricalOrder512 s site) t =
      rankSignatureOn512 (originalNamesInHistoricalOrder512 s site) u := by
    funext n
    simp only [rankSignatureOn512,d]
  simp only [deriveUsingOriginalTables512,reach,sparseCandidateFromOriginalTables512,rank,side]

def deriveOneShapeRow514 (s : Raw511) (d : Graph) (anchor site : Nat) : Option SparseOldEscape511 :=
  deriveUsingOriginalTables512 s (singleSiteShapeRankView514 s d anchor site) site

theorem the_single_site_structural_derivation_preserves_every_historical_sparse_escape514
    (s : Raw511) (d : Graph) (exactDirected : d = mixedDirectedGraph512 s) (anchor site : Nat) :
    deriveOneShapeRow514 s d anchor site =
      deriveUsingOriginalTables512 s (fullSccHistoricalRankTables514 s anchor) site := by
  have same : fullSccHistoricalRankTables514 s anchor = sharedOriginalRankTables512 s anchor :=
    (the_full_scc_historical_rank_tables_are_exactly_the_prior_tables_on_every_anchor514 s anchor).trans
      ((both_precontracted_rank_reads_are_the_original_historical_tables513 s anchor).trans
        (reading_materialized_original_tables_is_exactly_reading_the_shared_graph512 s anchor))
  unfold deriveOneShapeRow514
  rw [same]
  exact sharing_unchanged_directed_bits_and_one_trace_row_suffices_for_the_requested_escape514
    s _ _ site exactDirected rfl
    (a_single_historical_shape_worklist_reads_the_exact_requested_row514 s d exactDirected anchor site)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
