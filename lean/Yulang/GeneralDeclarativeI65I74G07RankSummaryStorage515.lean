import Yulang.GeneralDeclarativeI65I74G07SharedRankWords515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open SplitEscape446 (mask_lt_two_power446)

theorem erase_dups_name_stream_never_increases_the_number_of_positions515 (xs : List Nat) :
    xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => simp
  | x :: tail =>
    let rest := tail.filter fun n => !(n == x)
    have len : rest.length ≤ tail.length := List.length_filter_le _ _
    have smaller : rest.length < (x::tail).length := Nat.lt_succ_of_le len
    have ih := erase_dups_name_stream_never_increases_the_number_of_positions515 rest
    rw [List.eraseDups_cons]
    change rest.eraseDups.length + 1 ≤ tail.length + 1
    exact Nat.succ_le_succ (Nat.le_trans ih len)
termination_by xs.length

theorem stable_nat_association_index_has_at_most_one_entry_per_input_row515 {A : Type}
    (rows : List (Nat × A)) : (indexStableNatAssociation514 rows).size ≤ rows.length := by
  induction rows with
  | nil => simp [indexStableNatAssociation514]
  | cons x xs ih =>
    rw [indexStableNatAssociation514,List.length_cons]
    exact Nat.le_trans (Std.TreeMap.size_insert_le) (Nat.succ_le_succ ih)

theorem packet_summary_size_is_bounded_by_the_actual_distinct_label_keys515
    (d : ReverseSccAdjacency514) (base sites : List Nat) :
    (summarizeAllPacketRanks515 d base sites).size ≤ ((base ++ sites).map d.label).eraseDups.length ∧
      ((base ++ sites).map d.label).eraseDups.length ≤ base.length + sites.length := by
  constructor
  · unfold summarizeAllPacketRanks515
    simpa only [List.length_map] using stable_nat_association_index_has_at_most_one_entry_per_input_row515
      (((base ++ sites).map d.label).eraseDups.map fun key => (key,summarizeClassRanks515 d base sites key))
  · simpa only [List.length_map,List.length_append] using
      erase_dups_name_stream_never_increases_the_number_of_positions515 ((base ++ sites).map d.label)

theorem each_retained_word_is_bounded_by_its_source_positions_and_site_count515
    (d : ReverseSccAdjacency514) (base sites : List Nat) (key : Nat) (r : RankWordSummary515)
    (h : (summarizeAllPacketRanks515 d base sites)[key]? = some r) :
    r.baseWord < 2 ^ base.length ∧ r.namedBits.size ≤ sites.length := by
  unfold summarizeAllPacketRanks515 at h
  rw [lookup_mapped_key_returns_its_real_payload515] at h
  split at h
  · injection h with eq
    subst r
    constructor
    · exact mask_lt_two_power446 _ _
    · unfold summarizeClassRanks515
      simpa only [List.length_map] using
        stable_nat_association_index_has_at_most_one_entry_per_input_row515
          (sites.map fun a => (a,exactHistoricalRankBit515 d
            (predecessorIndexForClass515 d (d.label key)) key a))
  · nomatch h

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
