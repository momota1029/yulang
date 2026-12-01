import Yulang.GeneralDeclarativeI65I74G07MoveFrontRankWord515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

theorem sorting_attained_mask_words_preserves_the_number_strictly_below515 (values : List Nat) (r : Nat) :
    recodeUsedRank511 (values.mergeSort (· ≤ ·)) r = recodeUsedRank511 values r := by
  unfold recodeUsedRank511 countBeforeGrade511
  exact ((List.mergeSort_perm values _).filter _).length_eq

def listedAscendingRanks515 (values : List Nat) : List (Nat × Nat) :=
  (values.mergeSort (· ≤ ·)).zipIdx

theorem a_sorted_distinct_word_has_the_actual_count_as_its_index515
    (ordered : List Nat) (strict : ordered.Pairwise (· < ·)) (r : Nat) (hit : r ∈ ordered)
    (start : Nat) :
    ((ordered.zipIdx start).lookup r) = some (start + countBeforeGrade511 ordered r) := by
  induction ordered generalizing start with
  | nil => simp at hit
  | cons a rest ih =>
    have h := List.pairwise_cons.mp strict
    rcases List.mem_cons.mp hit with same | later
    · subst r
      have zero : (rest.filter fun seen => decide (seen < a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simp [Nat.not_lt_of_ge (Nat.le_of_lt (h.1 b hb))]
      simp [List.zipIdx_cons,countBeforeGrade511,zero]
    · have lt := h.1 r later
      have eq : (r == a) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt lt)
      rw [List.zipIdx_cons]
      simp only [List.lookup,eq,ih h.2 later (start+1), countBeforeGrade511,
        List.filter_cons,lt,decide_true,ite_true,List.length_cons]
      congr 1
      omega

theorem every_attained_word_has_its_exact_old_number_in_the_sorted_index515
    (values : List Nat) (unique : values.Nodup) (r : Nat) (hit : r ∈ values) :
    (indexStableNatAssociation514 (listedAscendingRanks515 values))[r]? =
      some (recodeUsedRank511 values r) := by
  rw [tree_index_reads_the_same_first_original_association_even_with_repeats514]
  let asc := values.mergeSort (· ≤ ·)
  have perm : List.Perm asc values := List.mergeSort_perm _ _
  have trans : ∀ (a b c : Nat), decide (a ≤ b) = true → decide (b ≤ c) = true →
      decide (a ≤ c) = true := fun _ _ _ ab bc =>
    decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  have total : ∀ (a b : Nat), (decide (a ≤ b) || decide (b ≤ a)) = true := by
    intro a b
    simpa only [Bool.or_eq_true,decide_eq_true_eq] using Nat.le_total a b
  have sorted : asc.Pairwise (fun (a b : Nat) => decide (a ≤ b)) :=
    List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b)) trans total values
  have nd : asc.Nodup := perm.nodup_iff.mpr unique
  have strict : asc.Pairwise (· < ·) :=
    (List.Pairwise.and sorted nd).imp fun h =>
      Nat.lt_of_le_of_ne (of_decide_eq_true h.1) h.2
  have eq := a_sorted_distinct_word_has_the_actual_count_as_its_index515 asc strict r
    (perm.mem_iff.mpr hit) 0
  unfold listedAscendingRanks515
  rw [eq,Nat.zero_add]
  exact congrArg some (sorting_attained_mask_words_preserves_the_number_strictly_below515 values r)

def firstColourOwnerIndex515 (keys : List (Nat × Nat)) : Std.TreeMap Nat Nat :=
  indexStableNatAssociation514 (keys.map fun p => (p.2,p.1))

theorem first_colour_owner_index_obeys_original_name_order_even_with_duplicates515
    (keys : List (Nat × Nat)) (j : Nat) :
    (firstColourOwnerIndex515 keys)[j]? = (keys.find? fun p => p.2 == j).map Prod.fst := by
  unfold firstColourOwnerIndex515
  rw [tree_index_reads_the_same_first_original_association_even_with_repeats514]
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk a v =>
      by_cases eq : j = v
      · subst v; simp
      · simp [List.lookup,ih,beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr (Ne.symm eq)]

def sparseHistoricalCandidateWithIndexedPalette515 (scored : List (Nat × Nat)) (side : Nat → Nat) :
    SparseOldEscape511 :=
  let values := (scored.map Prod.snd).eraseDups
  let numbering := indexStableNatAssociation514 (listedAscendingRanks515 values)
  let keys := scored.map fun entry => (entry.1,(numbering[entry.2]?).getD 0)
  let owners := firstColourOwnerIndex515 keys
  ⟨keys,List.ofFn fun j : Fin (values.length+1) => ((owners[j.val]?).map side).getD 2⟩

theorem indexed_ascending_numbers_and_first_colours_preserve_every_sparse_packet515
    (scored : List (Nat × Nat)) (side : Nat → Nat) :
    sparseHistoricalCandidateWithIndexedPalette515 scored side =
      sparseHistoricalCandidateFromScoredRows514 scored side := by
  let values := (scored.map Prod.snd).eraseDups
  let numbering := indexStableNatAssociation514 (listedAscendingRanks515 values)
  let keys := scored.map fun entry => (entry.1,recodeUsedRank511 values entry.2)
  have keyEq : (scored.map fun entry => (entry.1,(numbering[entry.2]?).getD 0)) = keys := by
    apply List.map_congr_left
    intro entry hit
    have attains : entry.2 ∈ values :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨entry,hit,rfl⟩)
    have nd : values.Nodup := erase_dups_rank_order_has_no_repeated_position515 _
    simp only [numbering,every_attained_word_has_its_exact_old_number_in_the_sorted_index515
      values nd entry.2 attains,Option.getD_some]
  unfold sparseHistoricalCandidateWithIndexedPalette515 sparseHistoricalCandidateFromScoredRows514
  change (⟨(scored.map fun entry => (entry.1,(numbering[entry.2]?).getD 0)),_⟩ : SparseOldEscape511) = ⟨keys,_⟩
  rw [keyEq]
  simp only [first_colour_owner_index_obeys_original_name_order_even_with_duplicates515,
    Option.map_map,Function.comp_def]
  rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
