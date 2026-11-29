import Yulang.GeneralDeclarativeI65I74G07StrictDagWordRead515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Contained Walk lookup run run_exact)
open SplitEscape446 (mask mask_lt_two_power446)

theorem original_rank_predecessor_search_equals_strict_quotient_walk515
    (d : ReverseSccAdjacency514) (edges : List (Nat × Nat))
    (support : Contained (lookup edges) d.quotientKeys)
    (same : d.backward = collectLiteralNeighbors514 (reversedStrictSeed514 edges))
    (a target : Nat) :
    (indexReachedTargets514 ((fastBackwardActualClassRow514 d target).filterMap id))[d.label a]?.isSome =
      run d.quotientKeys (lookup edges) (d.label a) (d.label target) := by
  rw [fastBackwardActualClassRow514,same,indexing_only_the_real_reached_names_preserves_strict_row_membership515]
  change indexedDirectedWalks514 d.quotientKeys (reversedStrictSeed514 edges)
    (d.label target) (d.label a) = _
  have reverseSupport := the_reverse_literal_seed_uses_the_same_actual_name_pool514 _ _ support
  rw [indexed_worklist_preserves_every_strict_original_directed_query514 _ _ reverseSupport]
  apply Bool.eq_iff_iff.mpr
  rw [run_exact reverseSupport,run_exact support]
  exact reversing_real_edges_reverses_exactly_original_nonempty_walks514 _ _ _

theorem one_packed_word_from_a_verified_quotient_table_matches_every_old_rank_bit515
    (d : ReverseSccAdjacency514) (edges : List (Nat × Nat)) (names : List Nat)
    (support : Contained (lookup edges) d.quotientKeys)
    (same : d.backward = collectLiteralNeighbors514 (reversedStrictSeed514 edges))
    (tab : RankContributionIndex515)
    (verified : checkedDAGWords515 d.quotientKeys edges
      (fun a => (rankContributionIndex515 d.label names).getD a 0) = some tab)
    (target : Nat) :
    (rankContributionIndex515 id names).getD target 0 |||
      strictWordFromLastActualEdges515 edges tab (d.label target) =
      mask names (exactHistoricalRankBit515 d
        (indexReachedTargets514 ((fastBackwardActualClassRow514 d target).filterMap id)) target) := by
  -- First identify the strict word, then preserve the literal equality bit separately.
  have strictExact : strictWordFromLastActualEdges515 edges tab (d.label target) =
      mask names (fun a => run d.quotientKeys (lookup edges) (d.label a) (d.label target)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [strict_DAG_words_only_report_bits_carried_by_nonempty_original_walks515 _ _ _ support tab verified,
      rank_mask_bit_reads_the_exact_original_position515]
    cases hn : names[i]? with
    | none =>
      simp [rank_contribution_index_reads_exact_name_bits515,rank_mask_bit_reads_the_exact_original_position515,hn]
    | some n =>
      simp only [rank_contribution_index_reads_exact_name_bits515,rank_mask_bit_reads_the_exact_original_position515,
        hn,Option.map_some,Option.getD_some,beq_iff_eq,run_exact support]
      constructor
      · rintro ⟨a,aw,eq⟩
        rwa [eq]
      · intro w
        exact ⟨d.label n,w,rfl⟩
  rw [rank_contribution_index_reads_exact_name_bits515,strictExact,← rank_mask_of_pointwise_or_is_bitwise_or_without_assumptions515]
  apply congrArg (mask names)
  funext a
  simp only [exactHistoricalRankBit515,id_eq,
    original_rank_predecessor_search_equals_strict_quotient_walk515 d edges support same]

theorem taking_the_low_bits_keeps_the_original_base_mask515 (base sites : List Nat) (p : Nat → Bool) :
    mask (base ++ sites) p % 2 ^ base.length = mask base p := by
  rw [mask_append_binary_words515,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mask_lt_two_power446 _ _)]

theorem taking_a_site_bit_from_the_packed_word_keeps_the_original_name_bit515
    (base sites : List Nat) (p : Nat → Bool) (i a : Nat) (h : sites[i]? = some a) :
    (mask (base ++ sites) p).testBit (base.length+i) = p a := by
  rw [rank_mask_bit_reads_the_exact_original_position515,List.getElem?_append_right (by omega)]
  rw [show base.length + i - base.length = i by omega,h]
  rfl

theorem mapping_packed_site_bits_keeps_the_original_site_order_even_with_duplicate_names515
    (sites : List Nat) (p : Nat → Bool) (read : Nat → Bool) (start : Nat)
    (bit : ∀ i a, sites[i]? = some a → read (start+i) = p a) :
    (sites.zipIdx start).map (fun row => (row.1,read row.2)) = sites.map (fun a => (a,p a)) := by
  induction sites generalizing start with
  | nil => rfl
  | cons a as ih =>
    simp only [List.zipIdx_cons,List.map_cons]
    have head : read start = p a := by simpa only [Nat.add_zero] using bit 0 a rfl
    rw [head,ih]
    intro i n h
    rw [show start+1+i = start+(i+1) by omega]
    exact bit (i+1) n h

def summarizeFromPackedRankWord515 (base sites : List Nat) (word : Nat) : RankWordSummary515 :=
  ⟨word % 2 ^ base.length,indexStableNatAssociation514
    ((sites.zipIdx base.length).map fun r => (r.1,word.testBit r.2))⟩

theorem packing_and_unpacking_base_and_named_site_bits_preserves_the_entire_summary515
    (base sites : List Nat) (p : Nat → Bool) :
    summarizeFromPackedRankWord515 base sites (mask (base ++ sites) p) =
      ⟨mask base p,indexStableNatAssociation514 (sites.map fun a => (a,p a))⟩ := by
  unfold summarizeFromPackedRankWord515
  rw [taking_the_low_bits_keeps_the_original_base_mask515,
    mapping_packed_site_bits_keeps_the_original_site_order_even_with_duplicate_names515 sites p _ _
      (taking_a_site_bit_from_the_packed_word_keeps_the_original_name_bit515 _ _ _)]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
