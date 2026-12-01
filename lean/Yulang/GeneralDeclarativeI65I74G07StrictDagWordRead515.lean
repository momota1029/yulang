import Yulang.GeneralDeclarativeI65I74G07CheckedDagWordBuilder515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run run_exact)

theorem a_nonempty_original_walk_with_loops_is_an_empty_or_nonempty_loop_free_walk515
    (edges : List (Nat × Nat)) {a b : Nat} (walk : Walk (lookup edges) a b) :
    a = b ∨ Walk (lookup (noSelfEdges515 edges)) a b := by
  induction walk with
  | @step a b edge =>
    by_cases eq : a = b
    · exact .inl eq
    · exact .inr (.step ((no_self_edge_membership_keeps_every_distinct_written_edge515 edges a b).mpr ⟨edge,eq⟩))
  | along _ _ p q =>
    rcases p with rfl | p <;> rcases q with rfl | q
    · exact .inl rfl
    · exact .inr q
    · exact .inr p
    · exact .inr (.along p q)

theorem every_loop_free_walk_is_still_an_original_strict_walk515
    (edges : List (Nat × Nat)) {a b : Nat} (walk : Walk (lookup (noSelfEdges515 edges)) a b) :
    Walk (lookup edges) a b := by
  induction walk with
  | step h => exact .step ((no_self_edge_membership_keeps_every_distinct_written_edge515 ..).mp h).1
  | along _ _ p q => exact .along p q

theorem every_nonempty_walk_has_a_real_final_edge_even_if_it_is_a_self_edge515
    (g : Graph) {a b : Nat} (walk : Walk g a b) :
    ∃ q, (a = q ∨ Walk g a q) ∧ g q b = true := by
  induction walk with
  | @step a b e => exact ⟨a,.inl rfl,e⟩
  | along before _ _ ih =>
    obtain ⟨q,p,e⟩ := ih
    rcases p with rfl | p
    · exact ⟨_,.inr before,e⟩
    · exact ⟨q,.inr (.along before p),e⟩

def strictWordFromLastActualEdges515 (edges : List (Nat × Nat)) (table : RankContributionIndex515)
    (target : Nat) : Nat :=
  wordUnionOfRows515 (fun u => table.getD u 0) (incomingRowsFromEdges515 edges target)

theorem strict_DAG_words_only_report_bits_carried_by_nonempty_original_walks515
    (scope : List Nat) (edges : List (Nat × Nat)) (own : Nat → Nat)
    (supported : Contained (lookup edges) scope) (t : RankContributionIndex515)
    (checked : checkedDAGWords515 scope edges own = some t) (target bit : Nat) :
    (strictWordFromLastActualEdges515 edges t target).testBit bit = true ↔
      ∃ a, Walk (lookup edges) a target ∧ (own a).testBit bit = true := by
  unfold strictWordFromLastActualEdges515
  rw [a_union_bit_comes_from_an_actual_listed_row515]
  constructor
  · rintro ⟨q,hit,one⟩
    have last := (incoming_index_reads_exactly_the_written_original_edges515 edges q target).mp hit
    have qHere := (supported q target last).1
    obtain ⟨a,atQ,bitAtA⟩ :=
      (checked_DAG_word_lookup_is_exact_on_every_active_vertex515 _ _ own supported t checked q bit qHere).mp one
    rcases atQ with rfl | p
    · exact ⟨_,.step last,bitAtA⟩
    · exact ⟨a,.along (every_loop_free_walk_is_still_an_original_strict_walk515 edges p) (.step last),bitAtA⟩
  · rintro ⟨a,p,bitAtA⟩
    obtain ⟨q,before,last⟩ := every_nonempty_walk_has_a_real_final_edge_even_if_it_is_a_self_edge515 _ p
    have qHere := (supported q target last).1
    have smaller : a = q ∨ Walk (lookup (noSelfEdges515 edges)) a q :=
      before.elim Or.inl (a_nonempty_original_walk_with_loops_is_an_empty_or_nonempty_loop_free_walk515 edges)
    refine ⟨q,(incoming_index_reads_exactly_the_written_original_edges515 edges q target).mpr last,?_⟩
    apply (checked_DAG_word_lookup_is_exact_on_every_active_vertex515 _ _ own supported t checked q bit qHere).mpr
    exact ⟨a,smaller,bitAtA⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
