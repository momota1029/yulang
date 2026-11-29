import Yulang.GeneralDeclarativeI65I74G07SharedRankWords515
import Init.Data.Nat.Bitwise.Lemmas

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open SplitEscape446 (mask bitValue)

theorem rank_mask_bit_reads_the_exact_original_position515 (ns : List Nat) (f : Nat → Bool) (i : Nat) :
    (mask ns f).testBit i = ((ns[i]?).map f).getD false := by
  induction ns generalizing i with
  | nil => simp [mask]
  | cons a as ih =>
    have small : bitValue (f a) < 2 ^ 1 := by cases f a <;> decide
    have head : mask (a :: as) f = 2 ^ 1 * mask as f + bitValue (f a) := rfl
    rw [head,Nat.testBit_two_pow_mul_add _ small]
    cases i with
    | zero => cases h : f a <;> simp [bitValue,h]
    | succ i => simp [ih]

theorem rank_mask_of_pointwise_or_is_bitwise_or_without_assumptions515
    (ns : List Nat) (f g : Nat → Bool) :
    mask ns (fun a => f a || g a) = mask ns f ||| mask ns g := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or,rank_mask_bit_reads_the_exact_original_position515]
  cases ns[i]? <;> rfl

theorem rank_mask_of_empty_predicate_is_zero515 (ns : List Nat) :
    mask ns (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [rank_mask_bit_reads_the_exact_original_position515,Nat.zero_testBit]
  cases ns[i]? <;> rfl

theorem mask_cons_is_one_position_push_in_bit_order515 (a : Nat) (as : List Nat) (f : Nat → Bool) :
    mask (a::as) f = ((mask as f) <<< 1) ||| bitValue (f a) := by
  have small : bitValue (f a) < 2 ^ 1 := by cases f a <;> decide
  rw [← Nat.shiftLeft_add_eq_or_of_lt small,Nat.shiftLeft_eq, Nat.mul_comm]
  rfl

abbrev RankContributionIndex515 := Std.TreeMap Nat Nat

def accumulatePowerContributions515 (tag : Nat → Nat) :
    List Nat → Nat → RankContributionIndex515 → RankContributionIndex515
  | [],_,tab => tab
  | a :: as,i,tab =>
    let key := tag a
    let next := tab.insert key (tab.getD key 0 ||| (1 <<< i))
    accumulatePowerContributions515 tag as (i+1) next

theorem each_indexed_contribution_is_the_exact_mask_for_that_key515 (tag : Nat → Nat)
    (ns : List Nat) (i : Nat) (tab : RankContributionIndex515) (k : Nat) :
    (accumulatePowerContributions515 tag ns i tab).getD k 0 =
      (tab.getD k 0 ||| ((mask ns fun a => tag a == k) <<< i)) := by
  induction ns generalizing i tab with
  | nil => simp [accumulatePowerContributions515,mask]
  | cons a as ih =>
    simp only [accumulatePowerContributions515,ih,Std.TreeMap.getD_insert,
      mask_cons_is_one_position_push_in_bit_order515,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add]
    rw [Nat.add_comm 1 i]
    by_cases same : tag a = k
    · have eq : compare k k = .eq := by simp
      simp only [same,beq_self_eq_true,bitValue,eq,↓reduceIte,Nat.or_assoc]
      rw [Nat.or_comm (1 <<< i)]
    · simp [beq_eq_false_iff_ne.mpr same,same,bitValue]

def rankContributionIndex515 (tag : Nat → Nat) (ns : List Nat) : RankContributionIndex515 :=
  accumulatePowerContributions515 tag ns 0 {}

theorem rank_contribution_index_reads_exact_name_bits515 (tag : Nat → Nat) (ns : List Nat) (k : Nat) :
    (rankContributionIndex515 tag ns).getD k 0 = mask ns (fun a => tag a == k) := by
  simp [rankContributionIndex515,each_indexed_contribution_is_the_exact_mask_for_that_key515]

def unionActualClassWords515 (tab : RankContributionIndex515) : List Nat → Nat
  | [] => 0
  | k :: rest => tab.getD k 0 ||| unionActualClassWords515 tab rest

theorem union_of_actually_reached_class_words_is_the_membership_mask515
    (tag : Nat → Nat) (names reached : List Nat) :
    unionActualClassWords515 (rankContributionIndex515 tag names) reached =
      mask names (fun a => reached.contains (tag a)) := by
  induction reached with
  | nil => simp [unionActualClassWords515,rank_mask_of_empty_predicate_is_zero515]
  | cons k ks ih =>
    rw [unionActualClassWords515,rank_contribution_index_reads_exact_name_bits515,ih,
      ← rank_mask_of_pointwise_or_is_bitwise_or_without_assumptions515]
    apply congrArg (mask names)
    funext a
    by_cases same : tag a = k
    · simp [same]
    · simp [same,beq_eq_false_iff_ne.mpr same]

def summarizeClassRanksSparse515 (d : ReverseSccAdjacency514) (sites : List Nat)
    (byName byLabel : RankContributionIndex515) (target : Nat) : RankWordSummary515 :=
  let reached := (fastBackwardActualClassRow514 d target).filterMap id
  let read := exactHistoricalRankBit515 d (indexReachedTargets514 reached) target
  let word := byName.getD target 0 ||| unionActualClassWords515 byLabel reached
  ⟨word,indexStableNatAssociation514 (sites.map fun a => (a,read a))⟩

theorem sparse_reached_word_contributions_match_the_entire_original_summary515
    (d : ReverseSccAdjacency514) (base sites : List Nat) (target : Nat) :
    summarizeClassRanksSparse515 d sites (rankContributionIndex515 id base)
      (rankContributionIndex515 d.label base) target = summarizeClassRanks515 d base sites target := by
  unfold summarizeClassRanksSparse515 summarizeClassRanks515 predecessorIndexForClass515 fastBackwardActualClassRow514
  dsimp only
  congr 1
  rw [rank_contribution_index_reads_exact_name_bits515,union_of_actually_reached_class_words_is_the_membership_mask515,
    ← rank_mask_of_pointwise_or_is_bitwise_or_without_assumptions515]
  apply congrArg (mask base)
  funext a
  simp only [exactHistoricalRankBit515,id_eq,
    an_indexed_target_is_present_exactly_when_it_was_actually_listed514]

def summarizeAllPacketRanksSparse515 (d : ReverseSccAdjacency514) (base sites : List Nat) : RankWordIndex515 :=
  let byName := rankContributionIndex515 id base
  let byLabel := rankContributionIndex515 d.label base
  indexStableNatAssociation514 (((base ++ sites).map d.label).eraseDups.map fun key =>
    (key,summarizeClassRanksSparse515 d sites byName byLabel key))

theorem only_visiting_reached_class_words_keeps_the_complete_packet_rank_index515
    (d : ReverseSccAdjacency514) (base sites : List Nat) :
    summarizeAllPacketRanksSparse515 d base sites = summarizeAllPacketRanks515 d base sites := by
  simp only [summarizeAllPacketRanksSparse515,summarizeAllPacketRanks515,
    sparse_reached_word_contributions_match_the_entire_original_summary515]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
