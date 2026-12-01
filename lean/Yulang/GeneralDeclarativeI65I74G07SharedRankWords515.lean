import Yulang.GeneralDeclarativeI65I74G07MoveFrontRankWord515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open SplitEscape446 (mask boundAtomNames writeNames)

/-- Historical input order before attaching the particular starting site. -/
def historicalRawNameStream515 (s : Raw511) : List Nat :=
  s.normal.ordinary.flatMap boundAtomNames ++
    ((s.normal.intervals ++ s.equations.flatMap flatBounds511).flatMap (fun x => [x.1,x.2]) ++
      s.equations.flatMap writeNames)

theorem historical_site_names_are_an_exact_front_insertion515 (s : Raw511) (site : Nat) :
    originalNamesInHistoricalOrder512 s site = (site :: historicalRawNameStream515 s).eraseDups := rfl

def exactHistoricalRankBit515 (d : ReverseSccAdjacency514) (reached : Std.TreeMap Nat Unit)
    (target : Nat) (name : Nat) : Bool :=
  (name == target) || (reached[d.label name]?).isSome

structure RankWordSummary515 where
  baseWord : Nat
  namedBits : Std.TreeMap Nat Bool

abbrev RankWordIndex515 := Std.TreeMap Nat RankWordSummary515

/-- Transiently use one strict predecessor row; keep the base word and site bits only. -/
def summarizeClassRanks515 (d : ReverseSccAdjacency514) (base sites : List Nat)
    (target : Nat) : RankWordSummary515 :=
  let P := exactHistoricalRankBit515 d (predecessorIndexForClass515 d (d.label target)) target
  ⟨mask base P,indexStableNatAssociation514 (sites.map fun a => (a,P a))⟩

def summarizeAllPacketRanks515 (d : ReverseSccAdjacency514) (base sites : List Nat) : RankWordIndex515 :=
  indexStableNatAssociation514 (((base ++ sites).map d.label).eraseDups.map fun key =>
    (key,summarizeClassRanks515 d base sites key))

theorem lookup_mapped_key_returns_its_real_payload515 {A : Type}
    (keys : List Nat) (read : Nat → A) (key : Nat) :
    (indexStableNatAssociation514 (keys.map fun n => (n,read n)))[key]? =
      if key ∈ keys then some (read key) else none := by
  rw [tree_index_reads_the_same_first_original_association_even_with_repeats514]
  induction keys with
  | nil => simp
  | cons a rest ih =>
    by_cases h : key = a
    · subst a; simp
    · simp [List.lookup,beq_eq_false_iff_ne.mpr h,ih,h]

theorem every_name_in_the_packet_union_has_its_word_and_named_bits515
    (d : ReverseSccAdjacency514) (base sites : List Nat) (n : Nat) (hit : n ∈ base ++ sites) :
    (summarizeAllPacketRanks515 d base sites)[d.label n]? =
      some (summarizeClassRanks515 d base sites (d.label n)) := by
  have yes : d.label n ∈ ((base ++ sites).map d.label).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨n,hit,rfl⟩)
  simp only [summarizeAllPacketRanks515,lookup_mapped_key_returns_its_real_payload515,yes, ↓reduceIte]

-- Avoid eager evaluation of the fallback search on successful site-bit reads.
def readPacketRankWordOnce515 (d : ReverseSccAdjacency514) (base sites : List Nat)
    (tab : RankWordIndex515) (site : Nat) (position : Option Nat) (target : Nat) : Nat :=
  let row := match tab[target]? with
    | some cached => cached
    | none => summarizeClassRanks515 d base sites target
  let bit := match row.namedBits[site]? with
    | some b => b
    | none => exactHistoricalRankBit515 d (predecessorIndexForClass515 d (d.label target)) target site
  moveRankWordToFront515 row.baseWord position bit

theorem read_packet_word_matches_the_exact_site_word515 (d : ReverseSccAdjacency514)
    (source sites : List Nat) (site target : Nat) (h : site ∈ sites) :
    let base := source.eraseDups
    readPacketRankWordOnce515 d base sites (summarizeAllPacketRanks515 d base sites)
      site (positionInRankOrder515 base site) target =
      fastOneClassRankMask514 ((site :: source).eraseDups) d target := by
  let base := source.eraseDups
  let P := exactHistoricalRankBit515 d (predecessorIndexForClass515 d (d.label target)) target
  change readPacketRankWordOnce515 d base sites (summarizeAllPacketRanks515 d base sites)
    site (positionInRankOrder515 base site) target = _
  have hit : (summarizeAllPacketRanks515 d base sites)[target]? =
      if target ∈ ((base ++ sites).map d.label).eraseDups then
        some (summarizeClassRanks515 d base sites target) else none := by
    unfold summarizeAllPacketRanks515
    rw [lookup_mapped_key_returns_its_real_payload515]
  have same : readPacketRankWordOnce515 d base sites (summarizeAllPacketRanks515 d base sites)
      site (positionInRankOrder515 base site) target =
      moveRankWordToFront515 (mask base P) (positionInRankOrder515 base site) (P site) := by
    unfold readPacketRankWordOnce515
    rw [hit]
    by_cases found : target ∈ ((base ++ sites).map d.label).eraseDups <;>
      simp only [found,↓reduceIte,summarizeClassRanks515,lookup_mapped_key_returns_its_real_payload515,h,P]
  rw [same,moving_a_site_to_the_front_is_exact_in_the_first_name_order515]
  rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
