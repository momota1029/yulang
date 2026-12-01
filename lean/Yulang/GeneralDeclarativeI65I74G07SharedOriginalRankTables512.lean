import Yulang.GeneralDeclarativeI65I74G07HybridPreflightCache512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeGraphRows321 (structural)
open GeneralDeclarativeK2Graph321 (Descends Path)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open OpenTail414 (rawAliasGraph496 raw_alias_graph_exact496)
open OpenTail414.FiniteClosure496 (Graph Walk run close_contained run_eq run_exact)
open SplitEscape446 (nonemptyReaches)

structure SharedOriginalRankTables512 where
  directed : Graph
  pool : List Nat
  traces : Graph

def sharedOriginalRankTables512 (s : Raw511) (site : Nat) : SharedOriginalRankTables512 :=
  let directed := mixedDirectedGraph512 s
  let pool := originalMixedStructuralPool512 s site
  ⟨directed,pool,run pool (cachedMixedStructuralOn512 s directed)⟩

def sharedNonemptyReachOn512 (table : SharedOriginalRankTables512) (site n : Nat) : Bool :=
  table.pool.any fun last => table.traces site last && cachedAliasOn512 table.directed last n

def sharedEscapeSideOn512 (table : SharedOriginalRankTables512) (site n : Nat) : Nat :=
  if cachedAliasOn512 table.directed site n then 0
  else if sharedNonemptyReachOn512 table site n then 1 else 2

theorem the_shared_source_table_reads_exactly_the_same_nonempty_folded_path512
    (s : Raw511) (anchor site n : Nat) :
    sharedNonemptyReachOn512 (sharedOriginalRankTables512 s anchor) site n = true ↔
      nonemptyReaches (foldFlatRowsIntoBounds511 s) site n := by
  have cover := every_mixed_structural_edge_stays_in_the_finite_original_source_pool512 s anchor
  change ((originalMixedStructuralPool512 s anchor).any fun last =>
    run (originalMixedStructuralPool512 s anchor) (mixedStructuralEdgeBit512 s) site last &&
      mixedAliasBit512 s last n) = true ↔ _
  change _ ↔ ∃ first last,
    Descends (structural (foldFlatRowsIntoBounds511 s)) site first ∧
    Path (structural (foldFlatRowsIntoBounds511 s)) first last ∧
      GeneralDeclarativeLowerKnown321.Alias (foldFlatRowsIntoBounds511 s) last n
  rw [every_folded_structural_step_reads_the_original_literal_shape_with_mixed_reach512]
  simp only [List.any_eq_true,Bool.and_eq_true,run_exact cover,
    mixed_alias_bit_is_exact_and_implies_model_equivalence512,
    folded_alias_means_mutual_mixed_reach_and_no_new_semantic_assumption512]
  constructor
  · rintro ⟨last,_,walk,link⟩
    obtain ⟨first,edge,rest⟩ := a_nonempty_mixed_graph_walk_starts_with_an_actual_literal_descent512 walk
    exact ⟨first,last,edge,rest,link⟩
  · rintro ⟨first,last,edge,rest,link⟩
    have leading := Walk.step
      ((the_mixed_edge_evaluator_uses_exactly_the_original_literal_shape_and_child512 ..).mpr edge)
    have walk : Walk (mixedStructuralEdgeBit512 s) site last := by
      rcases original_mixed_source_path_is_empty_or_has_a_real_graph_walk512 rest with rfl|visited
      · exact leading
      · exact .along leading visited
    have checked := (run_exact cover site last).mpr walk
    rw [run_eq cover] at checked
    exact ⟨last,(close_contained cover _ _ _ checked).2,walk,link⟩

theorem shared_original_escape_side_is_identical_to_the_old_folded_side512
    (s : Raw511) (anchor site n : Nat) :
    sharedEscapeSideOn512 (sharedOriginalRankTables512 s anchor) site n =
      executableEscapeSide511 (foldFlatRowsIntoBounds511 s) site n := by
  have aliases : cachedAliasOn512 (sharedOriginalRankTables512 s anchor).directed site n =
      rawAliasGraph496 (foldFlatRowsIntoBounds511 s) site n := by
    change mixedAliasBit512 s site n = _
    apply Bool.eq_iff_iff.mpr
    exact (mixed_alias_bit_is_exact_and_implies_model_equivalence512 s site n).trans
      ((raw_alias_graph_exact496 ..).trans
        (folded_alias_means_mutual_mixed_reach_and_no_new_semantic_assumption512 s site n)).symm
  have reach : sharedNonemptyReachOn512 (sharedOriginalRankTables512 s anchor) site n =
      reachesNonemptyInRaw511 (foldFlatRowsIntoBounds511 s) site n := by
    apply Bool.eq_iff_iff.mpr
    exact (the_shared_source_table_reads_exactly_the_same_nonempty_folded_path512 s anchor site n).trans
      (computed_nonempty_raw_reach_uses_the_exact_original_path511 ..).symm
  simp only [sharedEscapeSideOn512,executableEscapeSide511,aliases,reach]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
