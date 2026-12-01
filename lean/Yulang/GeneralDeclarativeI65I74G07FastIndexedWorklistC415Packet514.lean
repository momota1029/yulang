import Yulang.GeneralDeclarativeI65I74G07ReachedOnlyRawShapes514

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414.FiniteClosure496 (Graph Contained lookup)
open SplitEscape446 (mask)

def fastBackwardActualClassRow514 (data : ReverseSccAdjacency514) (target : Nat) : List (Option Nat) :=
  indexedSeenReach514 (indexedStrictSuccessors514 data.backward (data.label target))
    (data.quotientKeys.eraseDups.length+1)

theorem indexed_seen_keeps_every_ordered_backward_quotient_row514
    (data : ReverseSccAdjacency514) (target : Nat) :
    fastBackwardActualClassRow514 data target = backwardActualClassRow514 data target := by
  simp only [fastBackwardActualClassRow514,backwardActualClassRow514,indexedStrictWorklist514,
    indexed_seen_reach_is_exactly_the_old_reach_from_the_same_artificial_start514]

def fastOneClassRankMask514 (names : List Nat) (data : ReverseSccAdjacency514) (target : Nat) : Nat :=
  let seen := indexReachedTargets514 ((fastBackwardActualClassRow514 data target).filterMap id)
  mask names fun x => (x == target) || (seen[data.label x]?).isSome

theorem indexed_seen_preserves_every_exact_historical_grade_mask514
    (names : List Nat) (data : ReverseSccAdjacency514) :
    fastOneClassRankMask514 names data = oneOnDemandSccRankMask514 names data := by
  funext a
  simp only [fastOneClassRankMask514,oneOnDemandSccRankMask514,indexed_seen_keeps_every_ordered_backward_quotient_row514]

def deriveOnlyActualReachedShape514 (original snapshot : Raw511) (data : ReverseSccAdjacency514)
    (adj : DirectedAdjacencyIndex514) (anchor site : Nat) : Option SparseOldEscape511 :=
  let alias := exactClassAliasBit514 data
  let pool := originalMixedStructuralPool512 snapshot anchor
  let seen := fastStrictCallback514 pool (rootIndexedShapeChildren514 adj data.label) site
  let reaches := fun n => reachedAnyLiteral514 seen (fun last => alias last n)
  if reaches site then none
  else
    let names := originalNamesInHistoricalOrder512 original site
    let scores := cacheHistoricalRankValuesByClass514 names data.label (fastOneClassRankMask514 names data)
    let side := fun n => if alias site n then 0 else if reaches n then 1 else 2
    some (sparseHistoricalCandidateFromScoredRows514 scores side)

theorem indexed_visited_and_actual_reached_only_keep_each_original_historical_escape514
    (s t : Raw511) (anchor site : Nat) :
    let data := historicalReverseAdjacency514 t
    let adj := shapeOwnerAdjacency514 t data.label
    deriveOnlyActualReachedShape514 s t data adj anchor site =
      deriveIndexedShapeOnDemand514 s t data adj anchor site := by
  let data := historicalReverseAdjacency514 t
  let alias := exactClassAliasBit514 data
  let pool := originalMixedStructuralPool512 t anchor
  let next := rootIndexedShapeChildren514 (shapeOwnerAdjacency514 t data.label) data.label
  let seen := strictSuccessorReach514 pool next site
  have oldAlias : alias = cachedAliasOn512 (mixedDirectedGraph512 t) :=
    exact_classes_supply_historical_aliases_without_a_directed_pair_cache514 _ _
      (every_original_mixed_bound_edge_stays_within_its_computed_pool512 t)
  have exactNext : next = literalShapeSuccessors514 t alias :=
    the_owner_index_keeps_every_ordered_literal_child_list514 _ _
  have child : ∀ a, next a ⊆ pool := by
    intro a b hb
    rw [exactNext,oldAlias] at hb
    have seed := (the_mixed_structure_callback_reads_the_historical_child_edges514 t _ a b).mp hb
    have fits : Contained (cachedMixedStructuralOn512 t (mixedDirectedGraph512 t)) pool :=
      every_mixed_structural_edge_stays_in_the_finite_original_source_pool512 t anchor
    exact (fits a b seed).2
  have reach (n : Nat) : reachedAnyLiteral514 seen (fun last => alias last n) =
      pool.any (fun last => seen.contains (some last) && alias last n) :=
    scanning_only_visited_actual_names_is_exactly_the_original_reached_test514 pool seen _
      (fun b hit => all_returned_actual_callback_targets_stay_within_the_explicit_pool514 _ _ child site b hit)
  change deriveOnlyActualReachedShape514 s t data (shapeOwnerAdjacency514 t data.label) anchor site = _
  unfold deriveOnlyActualReachedShape514 deriveIndexedShapeOnDemand514
  simp only [the_fast_strict_callback_returns_the_exact_original_ordered_list514,
    indexed_seen_preserves_every_exact_historical_grade_mask514]
  change (if reachedAnyLiteral514 seen (fun last => alias last site) then none else
    some (sparseHistoricalCandidateFromScoredRows514 _ (fun n =>
      if alias site n then 0 else if reachedAnyLiteral514 seen (fun last => alias last n) then 1 else 2))) = _
  simp only [reach]
  rfl

def discoverC415WithFastIndexedVisits514 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let raw := sparseOriginalRawAliasTable514 s
  let labels := indexedAliasAddressLookup514 (indexStableNatAssociation514 raw.addresses)
  let adj := shapeOwnerAdjacency514 s labels
  discoverC415ThroughExactOldRawCallback513 p (rawSiteWithFastVisited514 s labels adj)
    (fun n =>
      (fast_membership_and_reached_only_scan_preserve_the_exact_raw_shape_decision514 s labels n).trans
      ((indexing_shapes_and_the_guard_keeps_the_entire_original_raw_site_bit514 s labels n).trans
        (raw_structural_worklist_keeps_exactly_the_original_raw_site_cycle_bit514 s
          (fun a b => labels a == labels b)
          ((tree_indexed_raw_alias_graph_is_the_original_unindexed_label_read514 raw).trans
            (merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact514 s)) n)))

theorem indexed_visited_raw_preflight_keeps_the_exact_original_dependent_selection514 (p : Problem) :
    discoverC415WithFastIndexedVisits514 p = discoverOldClosedSelection511 p :=
  any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

def prepareFastIndexedVisitsAt514 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let table := historicalReverseAdjacency514 actual
  let adj := shapeOwnerAdjacency514 actual table.label
  let rank := deriveOnlyActualReachedShape514 s actual table adj v.rows.root
  let root ← rank v.rows.root
  let integer ← rank v.rows.intSlot
  let residual ← rank v.rows.residual
  let string ← rank v.rows.strSlot
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩

theorem the_visited_index_candidate_preserves_all_prepared_packets514 (p : Problem) (v : VerifiedClosed p) :
    prepareFastIndexedVisitsAt514 p v = prepareIndexedShapePacketAt514 p v := by
  have rewrite (site : Nat) :=
    indexed_visited_and_actual_reached_only_keep_each_original_historical_escape514
      p.state.core.current.ordinary (trimmableGraphRelationships512 p.state.core.current.ordinary) v.rows.root site
  simp only [prepareFastIndexedVisitsAt514,prepareIndexedShapePacketAt514,rewrite]

def computeFastIndexedVisitsC415Packet514 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverC415WithFastIndexedVisits514 p).bind (prepareFastIndexedVisitsAt514 p)

theorem indexed_visited_and_reached_only_preserve_all_wires_and_rejections514 (p : Problem) :
    computeFastIndexedVisitsC415Packet514 p = computeC415WithIndexedShapeOwners514 p := by
  have prepared : prepareFastIndexedVisitsAt514 p = prepareIndexedShapePacketAt514 p :=
    funext (the_visited_index_candidate_preserves_all_prepared_packets514 p)
  simp only [computeFastIndexedVisitsC415Packet514,computeC415WithIndexedShapeOwners514,prepared,
    indexed_visited_raw_preflight_keeps_the_exact_original_dependent_selection514,
    sharing_raw_shape_owner_rows_preserves_exact_dependent_C415_source514]

theorem every_final_visited_index_emission_replays_to_the_same_original_where514
    (p : Problem) (w : CompactSparseC415Packet511) (made : computeFastIndexedVisitsC415Packet514 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  apply the_no_global_reach_cache_result_replays_to_the_exact_entry_and_where514
  rw [← indexed_shape_owners_preserve_all_complete_C415_packets_and_every_rejection514,
    ← indexed_visited_and_reached_only_preserve_all_wires_and_rejections514]
  exact made

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
