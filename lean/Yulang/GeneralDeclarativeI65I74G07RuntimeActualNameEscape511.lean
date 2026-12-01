import Yulang.GeneralDeclarativeI65I74G07ActualNameHistoricalCheck511
import Yulang.GeneralDeclarativeI65I74G07SparseEscapeFixture511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeGraphRows321 (observed)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open OpenTail414 (checkRawSiteCycle496)
open List410 (checkExactEscape)

def deriveActualNameOldEscape511 (s : Raw511) (site : Nat) : Option SparseOldEscape511 :=
  let fold := foldFlatRowsIntoBounds511 s
  if checkRawSiteCycle496 fold site then none
  else some (actualNameSparseCandidate511 fold site)

theorem actual_name_sparse_producer_returns_a_verified_historical_certificate511
    (s : Raw511) (site : Nat) (w : SparseOldEscape511)
    (has : deriveActualNameOldEscape511 s site = some w) :
    checkSparseOldEscape511 s site w = true := by
  let fold := foldFlatRowsIntoBounds511 s
  cases flag : checkRawSiteCycle496 fold site with
  | true => simp [deriveActualNameOldEscape511,fold,flag] at has
  | false =>
    have made : actualNameSparseCandidate511 fold site = w :=
      Option.some.inj (by simpa [deriveActualNameOldEscape511,fold,flag] using has)
    subst w
    exact actual_names_candidate_passes_the_unmodified_sparse_check_in_the_historical_scope511 s site
      ((existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 fold site).mp flag)

theorem actual_name_sparse_producer_exists_exactly_for_the_original_C410_scope511
    (s : Raw511) (site : Nat) :
    (deriveActualNameOldEscape511 s site).isSome = true ↔
      ∃ w, checkExactEscape s site w = true := by
  rw [an_old_C410_witness_exists_exactly_for_no_cycle_in_the_folded_rank_graph511]
  rw [← existing_raw_site_test_is_clear_exactly_without_the_original_cycle511]
  unfold deriveActualNameOldEscape511
  cases h : checkRawSiteCycle496 (foldFlatRowsIntoBounds511 s) site <;> simp [h]

theorem direct_actual_name_producer_has_a_valid_two_entry_witness_at_any_high_raw_site511 (n : Nat) :
    ∃ w, deriveActualNameOldEscape511 (highRawEscapeSite511 n) n = some w ∧
      checkSparseOldEscape511 (highRawEscapeSite511 n) n w = true ∧ w.entries.length = 2 := by
  have hasOld := (existence_of_a_sparse_escape_is_exactly_historical_witness_existence511
    (highRawEscapeSite511 n) n).mp ⟨twoEntryEscape511 n,two_sparse_entries_pass_for_arbitrarily_high_actual_raw_sites511 n⟩
  obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp
    ((actual_name_sparse_producer_exists_exactly_for_the_original_C410_scope511 _ _).mpr hasOld)
  refine ⟨w,found,actual_name_sparse_producer_returns_a_verified_historical_certificate511 _ _ w found,?_⟩
  cases bit : checkRawSiteCycle496 (foldFlatRowsIntoBounds511 (highRawEscapeSite511 n)) n with
  | true => simp [deriveActualNameOldEscape511,bit] at found
  | false =>
    have shape : actualNameSparseCandidate511 (foldFlatRowsIntoBounds511 (highRawEscapeSite511 n)) n = w :=
      Option.some.inj (by simpa [deriveActualNameOldEscape511,bit] using found)
    rw [← shape]
    rw [(runtime_candidate_rank_and_palette_lengths_depend_on_actual_support511 _ _).1]
    have neq : (n+1 == n) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_succ_self n))
    change ([n,n,n+1] : List Nat).eraseDups.length = 2
    rw [List.eraseDups_cons]
    simp only [List.filter_cons,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,ite_false,
      neq,Bool.not_false,ite_true,List.filter_nil,List.length_cons]
    rw [List.eraseDups_cons]
    rfl


end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
