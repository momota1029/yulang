import Yulang.GeneralDeclarativeI65I74G07C410FoldedRanks511
import Yulang.GeneralDeclarativeI65I74ProjectedAliasClosure496

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeWitnessRank350 (rank)
open OpenTail414 (directedBoundGraph496 check_directed_bound_exact496)
open SplitEscape446 (mask predBits boundGrades pred_bits_exact446 rawLimit rank_grade_inside446
  rank_grade_outside446 bound_grade_monotone446 equal_active_grades_are_exact_SCC446
  bound_support_from_actual_rows446 nontrivial_bound_inside_support446)

def executablePredBit511 (s : Raw511) (a b : Nat) : Bool :=
  (a == b) || directedBoundGraph496 s a b

theorem executable_predecessor_bit_is_the_existing_directed_bound511 (s : Raw511) (a b : Nat) :
    executablePredBit511 s a b = true ↔ Bound s.normal a b := by
  unfold executablePredBit511
  simpa only [Bool.or_eq_true,beq_iff_eq] using check_directed_bound_exact496 s a b

def executableBoundGrades511 (s : Raw511) (limit : Nat) : List Nat :=
  let direct := directedBoundGraph496 s
  List.ofFn fun n : Fin limit => 1 + mask (List.range limit) (fun j => (j == n.val) || direct j n.val)

theorem executable_bound_grades_equal_the_original_logical_grade_signature511 (s : Raw511) (limit : Nat) :
    executableBoundGrades511 s limit = boundGrades s.normal limit := by
  unfold executableBoundGrades511 boundGrades
  dsimp only
  congr 1
  funext n
  congr 2
  funext j
  exact Bool.eq_iff_iff.mpr ((executable_predecessor_bit_is_the_existing_directed_bound511 s j n.val).trans
    pred_bits_exact446.symm)

def countBeforeGrade511 (values : List Nat) (value : Nat) : Nat :=
  (values.filter fun seen => decide (seen < value)).length

theorem attained_grade_counts_are_monotone511 {lo hi : Nat} (h : lo ≤ hi) (ls : List Nat) :
    countBeforeGrade511 ls lo ≤ countBeforeGrade511 ls hi := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases first : x < lo
    · have later := Nat.lt_of_lt_of_le first h
      simpa [countBeforeGrade511,first,later] using ih
    · by_cases later : x < hi
      · simpa [countBeforeGrade511,first,later] using Nat.le_succ_of_le ih
      · simpa [countBeforeGrade511,first,later] using ih

theorem attained_grade_counts_are_strict_at_an_actual_grade511 {lo hi : Nat} (lt : lo < hi)
    (ls : List Nat) (actual : lo ∈ ls) :
    countBeforeGrade511 ls lo < countBeforeGrade511 ls hi := by
  induction ls with
  | nil => cases actual
  | cons y ys ih =>
    rcases List.mem_cons.mp actual with rfl|inside
    · have smaller := attained_grade_counts_are_monotone511 (Nat.le_of_lt lt) ys
      simpa [countBeforeGrade511,Nat.lt_irrefl,lt] using Nat.lt_succ_of_le smaller
    · have smaller := ih inside
      by_cases k : y < lo
      · have later := Nat.lt_trans k lt
        simpa [countBeforeGrade511,k,later] using smaller
      · by_cases later : y < hi
        · simpa [countBeforeGrade511,k,later] using Nat.lt_succ_of_lt smaller
        · simpa [countBeforeGrade511,k,later] using smaller

def denseBoundRanks511 (s : Raw511) (limit : Nat) : List Nat :=
  let grades := executableBoundGrades511 s limit
  grades.map fun n => 1 + countBeforeGrade511 grades n

theorem dense_rank_of_an_actual_name_uses_its_own_verified_grade511 (s : Raw511) (limit k : Nat)
    (inside : k < limit) :
    rank (denseBoundRanks511 s limit) k =
      1 + countBeforeGrade511 (executableBoundGrades511 s limit) (rank (boundGrades s.normal limit) k) := by
  unfold denseBoundRanks511
  rw [executable_bound_grades_equal_the_original_logical_grade_signature511]
  simp [rank,boundGrades,inside]

private theorem actual_grade_is_in_its_list511 (s : Raw511) (limit k : Nat) (inside : k < limit) :
    rank (boundGrades s.normal limit) k ∈ executableBoundGrades511 s limit := by
  rw [executable_bound_grades_equal_the_original_logical_grade_signature511]
  apply List.mem_of_getElem? (i:=k)
  simp [rank,boundGrades,inside]

theorem dense_bound_rank_preserves_all_directed_raw_bounds511 (s : Raw511) (site : Nat) {lo hi}
    (holds : Bound s.normal lo hi) :
    rank (denseBoundRanks511 s (rawLimit s site)) lo ≤ rank (denseBoundRanks511 s (rawLimit s site)) hi := by
  let n := rawLimit s site
  have original := bound_grade_monotone446 (bound_support_from_actual_rows446 s site) holds
  rcases nontrivial_bound_inside_support446 (bound_support_from_actual_rows446 s site) holds with same|⟨i,j⟩
  · cases same; exact Nat.le_refl _
  · rw [dense_rank_of_an_actual_name_uses_its_own_verified_grade511 s n lo i,
      dense_rank_of_an_actual_name_uses_its_own_verified_grade511 s n hi j]
    exact Nat.add_le_add_left (attained_grade_counts_are_monotone511 original _) 1

theorem equal_dense_grades_at_active_names_are_genuine_bound_SCCs511 (s : Raw511) (limit a b : Nat)
    (aIn : a < limit) (bIn : b < limit)
    (same : rank (denseBoundRanks511 s limit) a = rank (denseBoundRanks511 s limit) b) :
    Bound s.normal a b ∧ Bound s.normal b a := by
  rw [dense_rank_of_an_actual_name_uses_its_own_verified_grade511 s limit a aIn,
    dense_rank_of_an_actual_name_uses_its_own_verified_grade511 s limit b bIn] at same
  apply equal_active_grades_are_exact_SCC446 aIn bIn
  have countEq := Nat.add_left_cancel same
  by_cases exact : rank (boundGrades s.normal limit) a = rank (boundGrades s.normal limit) b
  · exact exact
  · rcases Nat.lt_or_gt_of_ne exact with first|other
    · have bad := attained_grade_counts_are_strict_at_an_actual_grade511 first _
        (actual_grade_is_in_its_list511 s limit a aIn)
      omega
    · have bad := attained_grade_counts_are_strict_at_an_actual_grade511 other _
        (actual_grade_is_in_its_list511 s limit b bIn)
      omega

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
