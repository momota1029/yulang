import Yulang.GeneralDeclarativeI65I74G07OnDemandC415Packet514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained lookup run)
open SplitEscape446 (mask mask_lt_two_power446)
open FiniteWorklist (Path)

theorem visiting_finitely_many_actual_vertices_keeps_the_seen_list_duplicate_free514
    {A : Type} [DecidableEq A] (succ : A → List A) (fuel : Nat) (seen todo : List A)
    (h : seen.Nodup) : (FiniteWorklist.explore succ fuel seen todo).Nodup := by
  induction fuel generalizing seen todo with
  | zero => exact h
  | succ k ih =>
    induction todo generalizing seen with
    | nil => exact h
    | cons a tail inner =>
      rw [FiniteWorklist.explore_cons]
      by_cases known : a ∈ seen
      · rw [ite_eq_left known]
        exact inner seen h
      · rw [ite_eq_right known]
        exact ih _ _ (List.nodup_cons.mpr ⟨known,h⟩)

theorem strict_single_source_seen_names_have_at_most_one_sentinel_plus_the_finite_pool514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) (a : Nat) :
    (strictWorklistReach514 pool edges a).length ≤ pool.eraseDups.length + 1 := by
  have h : (strictWorklistReach514 pool edges a).Nodup :=
    visiting_finitely_many_actual_vertices_keeps_the_seen_list_duplicate_free514 _ _ [] _ (by simp)
  have within : strictWorklistReach514 pool edges a ⊆ strictWorklistScope514 pool := by
    intro x found
    cases x with
    | none => exact List.mem_cons_self
    | some b =>
      have access := (single_source_worklist_equals_the_old_finite_strict_directed_closure514 pool edges support a b).mp found
      have poolMember := (finite_nonempty_directed_closure_retains_both_actual_endpoints513 _ _ support a b access).2
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,List.mem_eraseDups.mpr poolMember,rfl⟩)
  simpa [strictWorklistScope514] using h.length_le_of_subset within

theorem a_single_backward_cacheless_row_uses_at_most_one_sentinel_and_its_actual_class_keys514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) (target : Nat) :
    (backwardActualClassRow514 (reverseSccAdjacency514 pool edges) target).length ≤
      (reverseSccAdjacency514 pool edges).quotientKeys.eraseDups.length + 1 := by
  let lab := (reverseSccAdjacency514 pool edges).label
  let keys := (pool.map lab).eraseDups
  let es := renameDirectedSeeds513 lab edges
  have same : backwardActualClassRow514 (reverseSccAdjacency514 pool edges) target =
      strictWorklistReach514 keys (reversedStrictSeed514 es) (lab target) := by
    have eq : indexedStrictSuccessors514 (collectLiteralNeighbors514 (reversedStrictSeed514 es)) (lab target) =
        successorsFromStrictStart514 (reversedStrictSeed514 es) (lab target) := by
      funext a
      simp only [indexedStrictSuccessors514,successorsFromStrictStart514,
        an_indexed_adjacency_row_equals_the_written_outgoing_edge_list514]
    change FiniteWorklist.reachable
      (indexedStrictSuccessors514 (collectLiteralNeighbors514 (reversedStrictSeed514 es)) (lab target))
        (keys.eraseDups.length+1) none = _
    rw [eq]
    simp [strictWorklistReach514,strictWorklistScope514,Nat.add_comm]
  rw [same]
  exact strict_single_source_seen_names_have_at_most_one_sentinel_plus_the_finite_pool514 keys _
    (the_reverse_literal_seed_uses_the_same_actual_name_pool514 _ _
      (quotient_directed_seed_edges_stay_in_the_mapped_finite_support513 pool lab edges support)) (lab target)

theorem each_on_demand_signature_uses_at_most_its_actual_name_count_in_logical_bits514
    (names : List Nat) (d : ReverseSccAdjacency514) (n : Nat) :
    oneOnDemandSccRankMask514 names d n < 2 ^ names.length := by
  unfold oneOnDemandSccRankMask514
  exact mask_lt_two_power446 _ _

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
