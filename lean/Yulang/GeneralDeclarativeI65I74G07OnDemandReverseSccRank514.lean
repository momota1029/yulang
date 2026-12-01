import Yulang.GeneralDeclarativeI65I74G07IndexedRankC415Packet514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained lookup run run_exact)
open SplitEscape446 (mask)

structure ReverseSccAdjacency514 where
  labelIndex : Std.TreeMap Nat Nat
  quotientKeys : List Nat
  backward : DirectedAdjacencyIndex514

def ReverseSccAdjacency514.label (d : ReverseSccAdjacency514) : Nat → Nat :=
  indexedAliasAddressLookup514 d.labelIndex

def reverseSccAdjacency514 (pool : List Nat) (edges : List (Nat × Nat)) : ReverseSccAdjacency514 :=
  let tab := fullSCCRepresentativeTable514 pool edges
  let labels := indexStableNatAssociation514 tab.addresses
  let f := indexedAliasAddressLookup514 labels
  let keys := (pool.map f).eraseDups
  let quotient := renameDirectedSeeds513 f edges
  ⟨labels,keys,collectLiteralNeighbors514 (reversedStrictSeed514 quotient)⟩

theorem reverse_scc_adjacency_keeps_the_same_actual_labels_and_inactive_fallback514
    (pool : List Nat) (edges : List (Nat × Nat)) :
    (reverseSccAdjacency514 pool edges).label = (fullSCCRepresentativeTable514 pool edges).lookup :=
  indexed_alias_address_lookup_keeps_the_old_inactive_and_active_value514 _

def backwardActualClassRow514 (d : ReverseSccAdjacency514) (target : Nat) : List (Option Nat) :=
  indexedStrictWorklist514 d.quotientKeys.eraseDups.length d.backward (d.label target)

theorem a_single_backward_quotient_worklist_reads_the_original_strict_predecessors514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) (a b : Nat) :
    (backwardActualClassRow514 (reverseSccAdjacency514 pool edges) b).contains
      (some ((reverseSccAdjacency514 pool edges).label a)) = run pool (lookup edges) a b := by
  let labels := indexStableNatAssociation514 (fullSCCRepresentativeTable514 pool edges).addresses
  let f := indexedAliasAddressLookup514 labels
  let keys := (pool.map f).eraseDups
  let quotient := renameDirectedSeeds513 f edges
  have fExact : f = (fullSCCRepresentativeTable514 pool edges).lookup :=
    indexed_alias_address_lookup_keeps_the_old_inactive_and_active_value514 _
  have safe : WalkSoundClasses513 f (lookup edges) := by
    rw [fExact]
    exact full_SCC_labels_have_actual_original_bridges514 pool edges support
  have shortSupport : Contained (lookup quotient) keys :=
    quotient_directed_seed_edges_stay_in_the_mapped_finite_support513 pool f edges support
  have strict : run keys (lookup quotient) (f a) (f b) = run pool (lookup edges) a b := by
    exact congrFun (congrFun
      (closing_only_the_quotient_preserves_the_original_strict_closure_for_every_pair513 pool f edges support safe) a) b
  have reverse : run keys (lookup (reversedStrictSeed514 quotient)) (f b) (f a) =
      run keys (lookup quotient) (f a) (f b) := by
    apply Bool.eq_iff_iff.mpr
    rw [run_exact (the_reverse_literal_seed_uses_the_same_actual_name_pool514 _ _ shortSupport),
      run_exact shortSupport]
    exact reversing_real_edges_reverses_exactly_original_nonempty_walks514 _ _ _
  change indexedDirectedWalks514 keys (reversedStrictSeed514 quotient) (f b) (f a) = _
  rw [indexed_worklist_preserves_every_strict_original_directed_query514 _ _
    (the_reverse_literal_seed_uses_the_same_actual_name_pool514 _ _ shortSupport),reverse,strict]

def oneOnDemandSccRankMask514 (names : List Nat) (d : ReverseSccAdjacency514) (target : Nat) : Nat :=
  let reached := indexReachedTargets514 ((backwardActualClassRow514 d target).filterMap id)
  mask names (fun a => (a == target) || (reached[d.label a]?).isSome)

theorem every_on_demand_scc_rank_mask_is_the_historical_inclusive_predecessor_mask514
    (pool names : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) (target : Nat) :
    oneOnDemandSccRankMask514 names (reverseSccAdjacency514 pool edges) target =
      mask names (fun a => cachedDirectedOn512 (run pool (lookup edges)) a target) := by
  have member (a : Nat) :
      (((backwardActualClassRow514 (reverseSccAdjacency514 pool edges) target).filterMap id).contains
        ((reverseSccAdjacency514 pool edges).label a)) =
      (backwardActualClassRow514 (reverseSccAdjacency514 pool edges) target).contains
        (some ((reverseSccAdjacency514 pool edges).label a)) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.mem_filterMap,List.contains_iff_mem]
    constructor
    · rintro ⟨z,hit,eq⟩
      simpa only [show z = _ from eq] using hit
    · intro hit
      exact ⟨_,hit,rfl⟩
  let reached := indexReachedTargets514
    ((backwardActualClassRow514 (reverseSccAdjacency514 pool edges) target).filterMap id)
  have bit : (fun a => (a == target) ||
      (reached[(reverseSccAdjacency514 pool edges).label a]?).isSome) =
      (fun a => cachedDirectedOn512 (run pool (lookup edges)) a target) := by
    funext a
    simp only [reached,an_indexed_target_is_present_exactly_when_it_was_actually_listed514,member,
      a_single_backward_quotient_worklist_reads_the_original_strict_predecessors514 pool edges support,
      cachedDirectedOn512]
  exact congrArg (mask names) bit

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
