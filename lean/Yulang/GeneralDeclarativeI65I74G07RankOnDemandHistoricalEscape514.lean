import Yulang.GeneralDeclarativeI65I74G07OnDemandReverseSccRank514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained lookup run)

def exactClassAliasBit514 (data : ReverseSccAdjacency514) : Graph :=
  fun a b => data.label a == data.label b

theorem exact_classes_supply_historical_aliases_without_a_directed_pair_cache514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) :
    exactClassAliasBit514 (reverseSccAdjacency514 pool edges) = cachedAliasOn512 (run pool (lookup edges)) := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [exactClassAliasBit514,beq_iff_eq,reverse_scc_adjacency_keeps_the_same_actual_labels_and_inactive_fallback514,
    full_scc_label_equality_is_exactly_the_original_strong_component514 pool edges support]
  by_cases same : a = b
  · subst b
    simp [sameDirectedClass513,cachedAliasOn512,cachedDirectedOn512]
  · have h₁ : (a == b) = false := beq_eq_false_iff_ne.mpr same
    have h₂ : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
    simp [sameDirectedClass513,cachedAliasOn512,cachedDirectedOn512,h₁,h₂]

def historicalReverseAdjacency514 (s : Raw511) : ReverseSccAdjacency514 :=
  reverseSccAdjacency514 (mixedBoundPool512 s) (mixedBoundEdges512 s)

def deriveOnDemandHistoricalEscape514 (original snapshot : Raw511) (data : ReverseSccAdjacency514)
    (anchor site : Nat) : Option SparseOldEscape511 :=
  let alias := exactClassAliasBit514 data
  let pool := originalMixedStructuralPool512 snapshot anchor
  let seen := strictSuccessorReach514 pool (literalShapeSuccessors514 snapshot alias) site
  let reaches := fun n => pool.any (fun last => seen.contains (some last) && alias last n)
  if reaches site then none
  else
    let names := originalNamesInHistoricalOrder512 original site
    let scores := cacheHistoricalRankValuesByClass514 names data.label (oneOnDemandSccRankMask514 names data)
    let side := fun n => if alias site n then 0 else if reaches n then 1 else 2
    some (sparseHistoricalCandidateFromScoredRows514 scores side)

theorem demand_only_rank_and_class_aliasing_preserve_every_exact_historical_escape514
    (original snapshot : Raw511) (anchor site : Nat) :
    deriveOnDemandHistoricalEscape514 original snapshot (historicalReverseAdjacency514 snapshot) anchor site =
      deriveUsingOriginalTables512 original
        (singleSiteShapeRankView514 snapshot (mixedDirectedGraph512 snapshot) anchor site) site := by
  let pool := mixedBoundPool512 snapshot
  let edges := mixedBoundEdges512 snapshot
  let d := run pool (lookup edges)
  let support := every_original_mixed_bound_edge_stays_within_its_computed_pool512 snapshot
  let data := historicalReverseAdjacency514 snapshot
  let label := data.label
  let names := originalNamesInHistoricalOrder512 original site
  let t := singleSiteShapeRankView514 snapshot d anchor site
  have exactAlias : exactClassAliasBit514 data = cachedAliasOn512 d :=
    exact_classes_supply_historical_aliases_without_a_directed_pair_cache514 pool edges support
  have rank : oneOnDemandSccRankMask514 names data = rankSignatureOn512 names t := by
    funext n
    exact every_on_demand_scc_rank_mask_is_the_historical_inclusive_predecessor_mask514
      pool names edges support n
  have labels : ∀ a, sameDirectedClass513 t.directed a (label a) = true := by
    intro a
    change sameDirectedClass513 d a ((reverseSccAdjacency514 pool edges).label a) = true
    rw [reverse_scc_adjacency_keeps_the_same_actual_labels_and_inactive_fallback514]
    exact every_scc_representative_is_in_the_same_original_component514 pool edges support a
  have trans : DirectedTransitive513 t.directed :=
    finite_nonempty_directed_closure_is_transitive513 pool (lookup edges) support
  have seen (n : Nat) : (originalMixedStructuralPool512 snapshot anchor).any
      (fun last => (strictSuccessorReach514 (originalMixedStructuralPool512 snapshot anchor)
        (literalShapeSuccessors514 snapshot (cachedAliasOn512 d)) site).contains (some last) &&
        cachedAliasOn512 d last n) = sharedNonemptyReachOn512 t site n := by
    simp [t,singleSiteShapeRankView514,sharedNonemptyReachOn512]
  have side : (fun n =>
      if cachedAliasOn512 d site n then 0 else if sharedNonemptyReachOn512 t site n then 1 else 2) =
      sharedEscapeSideOn512 t site := by
    rfl
  change deriveOnDemandHistoricalEscape514 original snapshot data anchor site =
    deriveUsingOriginalTables512 original t site
  rw [← class_memoized_site_ranking_equals_the_old_sparse_output_when_labels_are_exact514
    original t label site trans labels]
  unfold deriveOnDemandHistoricalEscape514 deriveWithClassCachedRank514
  simp only [exactAlias, seen]
  change (if sharedNonemptyReachOn512 t site site then none else some
    (sparseHistoricalCandidateFromScoredRows514
      (cacheHistoricalRankValuesByClass514 names label (oneOnDemandSccRankMask514 names data))
      (fun n => if cachedAliasOn512 d site n then 0 else if sharedNonemptyReachOn512 t site n then 1 else 2))) = _
  rw [rank,side]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
