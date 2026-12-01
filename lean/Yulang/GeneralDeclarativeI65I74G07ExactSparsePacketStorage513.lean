import Yulang.GeneralDeclarativeI65I74G07PairMaterializationBound513
import Yulang.GeneralDeclarativeI65I74G07DualMaterializedC415512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

theorem stable_deduplication_cannot_increase_list_length513 {A : Type} [BEq A] (xs : List A) :
    xs.eraseDups.length ≤ xs.length := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons a as =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    apply Nat.succ_le_succ
    exact Nat.le_trans (stable_deduplication_cannot_increase_list_length513
      (as.filter (fun b => !b == a))) (List.length_filter_le ..)
termination_by xs.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

def storedPairAndPaletteCells513 (w : SparseOldEscape511) : Nat :=
  w.entries.length + w.palette.length

def storedRankNumericFields513 (w : SparseOldEscape511) : Nat :=
  2 * w.entries.length + w.palette.length

theorem precise_sparse_candidate_storage_depends_on_names_not_numeric_size513
    (s : Raw511) (site : Nat) :
    let w := actualNameSparseCandidate511 s site
    let n := (activeNames511 s site).length
    w.entries.length = n ∧ w.palette.length ≤ n+1 ∧
      storedPairAndPaletteCells513 w ≤ 2*n+1 ∧ storedRankNumericFields513 w ≤ 3*n+1 := by
  have size := runtime_candidate_rank_and_palette_lengths_depend_on_actual_support511 s site
  have values : (actualRankValues511 s site).length ≤ (activeNames511 s site).length := by
    unfold actualRankValues511
    exact Nat.le_trans (stable_deduplication_cannot_increase_list_length513 _) (by simp)
  dsimp only
  refine ⟨size.1,by rw [size.2]; omega,?_,?_⟩
  · unfold storedPairAndPaletteCells513
    rw [size.1,size.2]
    omega
  · unfold storedRankNumericFields513
    rw [size.1,size.2]
    omega

theorem every_returned_materialized_escape_has_a_linear_explicit_storage_bound513
    (s : Raw511) (anchor site : Nat) (w : SparseOldEscape511)
    (returned : deriveUsingOriginalTables512 s (buildMaterializedOriginalTables512 s anchor).read site = some w) :
    let n := (originalNamesInHistoricalOrder512 s site).length
    w.entries.length = n ∧ w.palette.length ≤ n+1 ∧
      storedPairAndPaletteCells513 w ≤ 2*n+1 ∧ storedRankNumericFields513 w ≤ 3*n+1 := by
  rw [reading_materialized_original_tables_is_exactly_reading_the_shared_graph512,
    an_escape_wire_using_shared_original_tables_is_pointwise_equal_to_the_old_wire512] at returned
  unfold deriveActualNameOldEscape511 at returned
  dsimp only at returned
  split at returned
  · contradiction
  · obtain rfl := (Option.some.inj returned).symm
    rw [historical_name_order_can_be_derived_from_the_unmodified_snapshot512]
    exact precise_sparse_candidate_storage_depends_on_names_not_numeric_size513 _ _

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
