import Yulang.GeneralDeclarativeI65I74G07RankValueCache514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph lookup)
open SplitEscape446 (mask)

theorem the_reflexive_directed_predecessor_observation_is_constant_within_a_strong_component514
    (g : Graph) (compose : DirectedTransitive513 g) {a b : Nat}
    (same : sameDirectedClass513 g a b = true) (x : Nat) :
    cachedDirectedOn512 g x a = cachedDirectedOn512 g x b := by
  rcases (same_directed_class_is_equality_or_two_nonempty_walks513 g a b).mp same with rfl|link
  · rfl
  apply Bool.eq_iff_iff.mpr
  simp only [cachedDirectedOn512,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro (rfl|left)
    · exact .inr link.1
    · exact .inr (compose _ _ _ left link.1)
  · rintro (rfl|right)
    · exact .inr link.2
    · exact .inr (compose _ _ _ right link.2)

private theorem rank_memo_lookup_zip514 (names : List Nat) (rank : Nat → Nat) (a : Nat) :
    (names.map fun n => (n,rank n)).lookup a = if a ∈ names then some (rank a) else none := by
  induction names with
  | nil => rfl
  | cons x xs ih =>
    by_cases same : a = x
    · subst x; simp
    · simp [List.lookup,beq_eq_false_iff_ne.mpr same,same,ih]

def cacheHistoricalRankValuesByClass514 (names : List Nat) (label rank : Nat → Nat) : List (Nat × Nat) :=
  let keys := (names.map label).eraseDups
  let data := cacheHistoricalRankValues514 keys rank
  names.map fun a => (a,(data.lookup (label a)).getD 0)

theorem one_mask_per_class_keeps_the_identical_scored_stable_historical_rows514
    (names : List Nat) (label rank : Nat → Nat) (stable : ∀ a, rank (label a) = rank a) :
    cacheHistoricalRankValuesByClass514 names label rank = cacheHistoricalRankValues514 names rank := by
  unfold cacheHistoricalRankValuesByClass514
  apply List.map_congr_left
  intro a found
  have member : label a ∈ (names.map label).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a,found,rfl⟩)
  simp only [cacheHistoricalRankValues514,rank_memo_lookup_zip514,member, ↓reduceIte,Option.getD_some,stable]

def deriveWithClassCachedRank514 (s : Raw511) (t : SharedOriginalRankTables512) (label : Nat → Nat)
    (site : Nat) : Option SparseOldEscape511 :=
  if sharedNonemptyReachOn512 t site site then none
  else
    let names := originalNamesInHistoricalOrder512 s site
    let scored := cacheHistoricalRankValuesByClass514 names label (rankSignatureOn512 names t)
    some (sparseHistoricalCandidateFromScoredRows514 scored (sharedEscapeSideOn512 t site))

theorem class_memoized_site_ranking_equals_the_old_sparse_output_when_labels_are_exact514
    (s : Raw511) (t : SharedOriginalRankTables512) (label : Nat → Nat) (site : Nat)
    (compose : DirectedTransitive513 t.directed)
    (comesFrom : ∀ a, sameDirectedClass513 t.directed a (label a) = true) :
    deriveWithClassCachedRank514 s t label site = deriveUsingOriginalTables512 s t site := by
  let names := originalNamesInHistoricalOrder512 s site
  have preserves (a : Nat) : rankSignatureOn512 names t (label a) = rankSignatureOn512 names t a := by
    unfold rankSignatureOn512
    congr 1
    funext n
    exact (the_reflexive_directed_predecessor_observation_is_constant_within_a_strong_component514
      t.directed compose (comesFrom a) n).symm
  have all := one_mask_per_class_keeps_the_identical_scored_stable_historical_rows514 names label
    (rankSignatureOn512 names t) preserves
  rw [← using_the_same_cached_masks_and_first_colours_preserves_every_site_result514]
  unfold deriveWithClassCachedRank514 deriveWithCachedRankOneSite514
  dsimp only
  change (if sharedNonemptyReachOn512 t site site then none else
    some (sparseHistoricalCandidateFromScoredRows514
      (cacheHistoricalRankValuesByClass514 names label (rankSignatureOn512 names t))
      (sharedEscapeSideOn512 t site))) = _
  rw [all]
  rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
