import Yulang.GeneralDeclarativeI65I74G07SharedOriginalRankTables512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open SplitEscape446 (boundAtomNames writeNames mask)

def originalNamesInHistoricalOrder512 (s : Raw511) (site : Nat) : List Nat :=
  (site :: (s.normal.ordinary.flatMap boundAtomNames ++
    ((s.normal.intervals ++ s.equations.flatMap flatBounds511).flatMap (fun x => [x.1,x.2]) ++
      s.equations.flatMap writeNames))).eraseDups

theorem historical_name_order_can_be_derived_from_the_unmodified_snapshot512 (s : Raw511) (site : Nat) :
    originalNamesInHistoricalOrder512 s site = activeNames511 (foldFlatRowsIntoBounds511 s) site := rfl

def rankSignatureOn512 (names : List Nat) (table : SharedOriginalRankTables512) (n : Nat) : Nat :=
  mask names (fun x => cachedDirectedOn512 table.directed x n)

theorem shared_ranking_is_exactly_the_previous_actual_name_signature512
    (s : Raw511) (anchor site : Nat) :
    rankSignatureOn512 (originalNamesInHistoricalOrder512 s site) (sharedOriginalRankTables512 s anchor) =
      actualNameRank511 (foldFlatRowsIntoBounds511 s) site := by
  funext n
  rw [rankSignatureOn512,historical_name_order_can_be_derived_from_the_unmodified_snapshot512]
  unfold actualNameRank511 actualNameRankOn511
  congr 1
  funext x
  exact mixed_bound_bit_without_a_copied_snapshot_matches_the_old_folded_bit512 s x n

def sparseCandidateFromRankAndColour512 (names : List Nat) (rank side : Nat → Nat) : SparseOldEscape511 :=
  let values := (names.map rank).eraseDups
  let code := fun n => recodeUsedRank511 values (rank n)
  ⟨names.map (fun n => (n,code n)),
    List.ofFn fun j : Fin (values.length+1) =>
      ((names.find? fun n => code n == j.val).map side).getD 2⟩

def sparseCandidateFromOriginalTables512 (s : Raw511) (table : SharedOriginalRankTables512)
    (site : Nat) : SparseOldEscape511 :=
  let names := originalNamesInHistoricalOrder512 s site
  sparseCandidateFromRankAndColour512 names (rankSignatureOn512 names table) (sharedEscapeSideOn512 table site)

theorem original_graph_candidate_is_the_exact_same_old_folded_sparse_packet512
    (s : Raw511) (anchor site : Nat) :
    sparseCandidateFromOriginalTables512 s (sharedOriginalRankTables512 s anchor) site =
      actualNameSparseCandidate511 (foldFlatRowsIntoBounds511 s) site := by
  have side : sharedEscapeSideOn512 (sharedOriginalRankTables512 s anchor) site =
      executableEscapeSide511 (foldFlatRowsIntoBounds511 s) site :=
    funext (shared_original_escape_side_is_identical_to_the_old_folded_side512 s anchor site)
  dsimp only [sparseCandidateFromOriginalTables512]
  rw [shared_ranking_is_exactly_the_previous_actual_name_signature512,side,
    historical_name_order_can_be_derived_from_the_unmodified_snapshot512]
  rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
