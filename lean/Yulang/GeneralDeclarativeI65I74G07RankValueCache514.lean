import Yulang.GeneralDeclarativeI65I74G07FusedStructuralC415Packet514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

def cacheHistoricalRankValues514 (names : List Nat) (rank : Nat → Nat) : List (Nat × Nat) :=
  names.map fun a => (a,rank a)

def sparseHistoricalCandidateFromScoredRows514 (scored : List (Nat × Nat)) (side : Nat → Nat) : SparseOldEscape511 :=
  let values := (scored.map Prod.snd).eraseDups
  let keys := scored.map fun entry => (entry.1,recodeUsedRank511 values entry.2)
  ⟨keys,List.ofFn fun j : Fin (values.length+1) =>
    ((keys.find? fun entry => entry.2 == j.val).map (fun entry => side entry.1)).getD 2⟩

def sparseHistoricalCandidateFromCachedValues514 (names : List Nat) (rank side : Nat → Nat) : SparseOldEscape511 :=
  sparseHistoricalCandidateFromScoredRows514 (cacheHistoricalRankValues514 names rank) side

theorem the_rank_cache_lists_the_same_actual_name_order_and_attained_masks514
    (names : List Nat) (rank : Nat → Nat) :
    (cacheHistoricalRankValues514 names rank).map Prod.fst = names ∧
      (cacheHistoricalRankValues514 names rank).map Prod.snd = names.map rank := by
  simp [cacheHistoricalRankValues514,List.map_map,Function.comp_def]

theorem caching_exact_rank_values_preserves_the_complete_ordered_sparse_candidate514
    (names : List Nat) (rank side : Nat → Nat) :
    sparseHistoricalCandidateFromCachedValues514 names rank side =
      sparseCandidateFromRankAndColour512 names rank side := by
  simp [sparseHistoricalCandidateFromCachedValues514,sparseHistoricalCandidateFromScoredRows514,
    sparseCandidateFromRankAndColour512,
    cacheHistoricalRankValues514,List.map_map,Function.comp_def, Option.map_map]
  apply List.ext_getElem
  · simp [List.length_ofFn,List.map_map,Function.comp_def]
  · intro i lhs rhs
    simp [List.getElem_ofFn]

def deriveWithCachedRankOneSite514 (s : Raw511) (t : SharedOriginalRankTables512) (site : Nat) :
    Option SparseOldEscape511 :=
  if sharedNonemptyReachOn512 t site site then none
  else
    let names := originalNamesInHistoricalOrder512 s site
    some (sparseHistoricalCandidateFromCachedValues514 names
      (rankSignatureOn512 names t) (sharedEscapeSideOn512 t site))

theorem using_the_same_cached_masks_and_first_colours_preserves_every_site_result514
    (s : Raw511) (t : SharedOriginalRankTables512) (site : Nat) :
    deriveWithCachedRankOneSite514 s t site = deriveUsingOriginalTables512 s t site := by
  simp only [deriveWithCachedRankOneSite514,deriveUsingOriginalTables512,
    sparseCandidateFromOriginalTables512,caching_exact_rank_values_preserves_the_complete_ordered_sparse_candidate514]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
