import Yulang.GeneralDeclarativeI65I74G07ReflexiveGraphTrimming512
import Yulang.GeneralDeclarativeI65I74G07MaterializedOriginalC415512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeGraphRows321 (observed structural)
open GeneralDeclarativeK2Graph321 (Path Descends)
open SplitEscape446 (nonemptyReaches)

theorem filtering_reflexive_rows_does_not_change_the_mixed_source_alias_or_view512 (s : Raw511) :
    (∀ a b, HybridSourceAlias512 (trimmableGraphRelationships512 s) a b ↔ HybridSourceAlias512 s a b) ∧
    originalHybridView512 (trimmableGraphRelationships512 s) = originalHybridView512 s := by
  have same (a b : Nat) : HybridSourceAlias512 (trimmableGraphRelationships512 s) a b ↔ HybridSourceAlias512 s a b := by
    simp only [HybridSourceAlias512,filtering_reflexive_rows_preserves_the_entire_mixed_directed_relation512]
  refine ⟨same,?_⟩
  funext a head
  apply propext
  simp only [originalHybridView512,same,filtering_reflexive_source_rows_preserves_every_actual_literal_shape512]

theorem copied_rank_value_read_is_independent_of_reflexive_literal_graph_rows512
    (s : Raw511) (anchor : Nat) :
    cachedDirectedOn512 (sharedOriginalRankTables512 (trimmableGraphRelationships512 s) anchor).directed =
      cachedDirectedOn512 (sharedOriginalRankTables512 s anchor).directed := by
  funext a b
  change mixedDirectedBit512 (trimmableGraphRelationships512 s) a b = mixedDirectedBit512 s a b
  apply Bool.eq_iff_iff.mpr
  simp only [mixed_directed_bit_decides_the_independent_original_source_relation512,
    filtering_reflexive_rows_preserves_the_entire_mixed_directed_relation512]

theorem shared_original_path_read_is_independent_of_reflexive_literal_graph_rows512
    (s : Raw511) (anchor site n : Nat) :
    sharedNonemptyReachOn512 (sharedOriginalRankTables512 (trimmableGraphRelationships512 s) anchor) site n =
      sharedNonemptyReachOn512 (sharedOriginalRankTables512 s anchor) site n := by
  apply Bool.eq_iff_iff.mpr
  simp only [the_shared_source_table_reads_exactly_the_same_nonempty_folded_path512]
  have same := filtering_reflexive_rows_does_not_change_the_mixed_source_alias_or_view512 s
  unfold nonemptyReaches
  simp only [every_folded_structural_step_reads_the_original_literal_shape_with_mixed_reach512,
    folded_alias_means_mutual_mixed_reach_and_no_new_semantic_assumption512,same.1,same.2]

theorem shared_original_escape_colours_ignore_reflexive_literal_graph_rows512
    (s : Raw511) (anchor site : Nat) :
    sharedEscapeSideOn512 (sharedOriginalRankTables512 (trimmableGraphRelationships512 s) anchor) site =
      sharedEscapeSideOn512 (sharedOriginalRankTables512 s anchor) site := by
  funext n
  simp only [sharedEscapeSideOn512,cachedAliasOn512,
    copied_rank_value_read_is_independent_of_reflexive_literal_graph_rows512,
    shared_original_path_read_is_independent_of_reflexive_literal_graph_rows512]

theorem lifting_trimmed_tables_keeps_the_whole_wire_because_name_order_is_still_original512
    (s : Raw511) (anchor site : Nat) :
    deriveUsingOriginalTables512 s (buildMaterializedOriginalTables512 (trimmableGraphRelationships512 s) anchor).read site =
      deriveUsingOriginalTables512 s (buildMaterializedOriginalTables512 s anchor).read site := by
  have rank : rankSignatureOn512 (originalNamesInHistoricalOrder512 s site)
      (sharedOriginalRankTables512 (trimmableGraphRelationships512 s) anchor) =
      rankSignatureOn512 (originalNamesInHistoricalOrder512 s site) (sharedOriginalRankTables512 s anchor) := by
    funext n
    unfold rankSignatureOn512
    rw [copied_rank_value_read_is_independent_of_reflexive_literal_graph_rows512]
  simp only [reading_materialized_original_tables_is_exactly_reading_the_shared_graph512,
    deriveUsingOriginalTables512,sparseCandidateFromOriginalTables512,
    shared_original_path_read_is_independent_of_reflexive_literal_graph_rows512,
    shared_original_escape_colours_ignore_reflexive_literal_graph_rows512,rank]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
