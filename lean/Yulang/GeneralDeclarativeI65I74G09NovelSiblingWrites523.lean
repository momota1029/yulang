import Yulang.GeneralDeclarativeI65I74G07MatchRetainedRows509
import Yulang.GeneralDeclarativeI65I74G07TransportOriginal509

namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open ResidualScope508

/-- The rows obtained from a fixed actual retained-source pass which
were not present at its start. Physical equality retains occurrence,
declaration ordinal, output ordinal, target, body and typed RHS. -/
def novelG09Rows523 (p : FullProblem) (rows : List (RetainedEquation p.state.base)) :
    List (RetainedEquation p.state.base) :=
  rows.filter (fun row => !checkExistingWrite509 p (decodeRowWrite509 row))

def applyNovelG09Rows523 (p : FullProblem) (rows : List (RetainedEquation p.state.base)) :
    FullProblem :=
  appendExactRows509 p (novelG09Rows523 p rows)

theorem an_actual_pass_has_no_novel_rows_iff_each_its_physical_writes_is_already_retained523
    (p : FullProblem) (rows : List (RetainedEquation p.state.base)) :
    novelG09Rows523 p rows = [] ↔
      ∀ w ∈ rows, ∃ retained ∈ p.state.retained, decodeRowWrite509 retained = decodeRowWrite509 w := by
  constructor
  · intro no row actual
    apply (the_old_write_equality_checks_an_independently_stored_physical_row509 ..).mp
    cases hit : checkExistingWrite509 p (decodeRowWrite509 row) with
    | true => rfl
    | false =>
      have h : row ∈ novelG09Rows523 p rows :=
        List.mem_filter.mpr ⟨actual,by simp [hit]⟩
      rw [no] at h
      exact False.elim (List.not_mem_nil h)
  · intro old
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro row h
    obtain ⟨actual,fresh⟩ := List.mem_filter.mp h
    have yes := (the_old_write_equality_checks_an_independently_stored_physical_row509 ..).mpr (old row actual)
    simp [yes] at fresh

/-- No-op here is literal absence of novel *physical* retained writes,
not an assertion that a compiler's other transition types have stopped. -/
theorem applying_a_pass_keeps_the_original_demand_and_old_problem523
    (p : FullProblem) (rows : List (RetainedEquation p.state.base)) :
    (applyNovelG09Rows523 p rows).old = p.old ∧ (applyNovelG09Rows523 p rows).root = p.root :=
  ⟨rfl,rfl⟩

theorem the_same_source_rows_are_all_represented_after_one_actual_append523
    (p : FullProblem) (rows : List (RetainedEquation p.state.base)) :
    ∀ row ∈ rows, ∃ stored ∈ (applyNovelG09Rows523 p rows).state.retained,
      decodeRowWrite509 stored = decodeRowWrite509 row := by
  intro row actual
  change ∃ stored ∈ p.state.retained ++ novelG09Rows523 p rows,
    decodeRowWrite509 stored = decodeRowWrite509 row
  cases hit : checkExistingWrite509 p (decodeRowWrite509 row) with
  | false =>
    exact ⟨row,List.mem_append_right _ (List.mem_filter.mpr ⟨actual,by simp [hit]⟩),rfl⟩
  | true =>
    obtain ⟨stored,old,same⟩ := (the_old_write_equality_checks_an_independently_stored_physical_row509 ..).mp hit
    exact ⟨stored,List.mem_append_left _ old,same⟩

theorem a_second_pass_of_the_same_exact_write_batch_does_not_extend_the_ledger523
    (p : FullProblem) (rows : List (RetainedEquation p.state.base)) :
    novelG09Rows523 (applyNovelG09Rows523 p rows) rows = [] :=
  (an_actual_pass_has_no_novel_rows_iff_each_its_physical_writes_is_already_retained523 ..).mpr
    (the_same_source_rows_are_all_represented_after_one_actual_append523 p rows)

/-- Dropping already retained exact physical writes preserves the all-fit
meaning of the original batch, without claiming a model always exists. -/
theorem filtering_only_previously_retained_physical_writes_preserves_each_postfit523
    (p : FullProblem) (rows : List (RetainedEquation p.state.base)) (m : I72.Model) :
    FitsFull (applyNovelG09Rows523 p rows).state m ↔
      FitsFull (appendExactRows509 p rows).state m := by
  rw [applyNovelG09Rows523,appending_original_target_rows_keeps_all_old_constraints509,
    appending_original_target_rows_keeps_all_old_constraints509]
  constructor
  · rintro ⟨old,extra⟩
    refine ⟨old,fun row actual => ?_⟩
    cases hit : checkExistingWrite509 p (decodeRowWrite509 row) with
    | false => exact extra row (List.mem_filter.mpr ⟨actual,by simp [hit]⟩)
    | true =>
      obtain ⟨stored,had,same⟩ := (the_old_write_equality_checks_an_independently_stored_physical_row509 ..).mp hit
      exact (identical_physical_write_data_gives_identical_retained_meaning509 m stored row same).mp
        (old.2 stored had)
  · rintro ⟨old,all⟩
    exact ⟨old,fun row isNew => all row (List.mem_filter.mp isNew).1⟩

def retainG09SourceLedger523 {p : FullProblem} (s : SourceLedger502 p)
    (rows : List (RetainedEquation p.state.base)) : SourceLedger502 (applyNovelG09Rows523 p rows) :=
  appendSourceLedger509 (novelG09Rows523 p rows) s

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
