import Yulang.GeneralDeclarativeI65I74G21UnionConstructiveCountermodel541

namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

def checkDistinctFiniteUnionSliceEntailment541 (cs : List UnionRowConstraint541)
    (a b : RowTerm Nat) : Bool :=
  (enumerateUnionFlags541 (finiteUnionQueryRoster541 cs a b).eraseDups).all (testUnionQueryOnFlags541 cs a b)

theorem union_query_depends_only_on_written_flag_names541
    (cs : List UnionRowConstraint541) (a b : RowTerm Nat) {x y : UnionRowFlags541}
    (agree : ∀ n ∈ finiteUnionQueryRoster541 cs a b, x n = y n) :
    testUnionQueryOnFlags541 cs a b x = testUnionQueryOnFlags541 cs a b y := by
  have premises : checkUnionRowPremises541 cs x = checkUnionRowPremises541 cs y := by
    unfold checkUnionRowPremises541
    have each (c : UnionRowConstraint541) (member : c ∈ cs) :
        unionFlagImplies541 (evalWrittenRowFlags541 x c.1) (evalWrittenRowFlags541 x c.2) =
        unionFlagImplies541 (evalWrittenRowFlags541 y c.1) (evalWrittenRowFlags541 y c.2) := by
      rw [flags_agreeing_on_a_written_row_roster_compute_its_same_truth_value541 c.1
      (fun n h => agree n (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c,member,List.mem_append_left _ h⟩))),
      flags_agreeing_on_a_written_row_roster_compute_its_same_truth_value541 c.2
      (fun n h => agree n (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c,member,List.mem_append_right _ h⟩)))]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro ok c mem
      exact (each c mem).symm.trans (ok c mem)
    · intro ok c mem
      exact (each c mem).trans (ok c mem)
  have left := flags_agreeing_on_a_written_row_roster_compute_its_same_truth_value541 a (a := x) (b := y)
      (fun n h => agree n (List.mem_append_right _ (List.mem_append_left _ h)))
  have right := flags_agreeing_on_a_written_row_roster_compute_its_same_truth_value541 b (a := x) (b := y)
      (fun n h => agree n (List.mem_append_right _ (List.mem_append_right _ h)))
  rw [testUnionQueryOnFlags541, testUnionQueryOnFlags541, premises, left, right]

theorem deduplicated_union_checker_returns_the_same_boolean541
    (cs : List UnionRowConstraint541) (a b : RowTerm Nat) :
    checkDistinctFiniteUnionSliceEntailment541 cs a b = checkFiniteUnionSliceEntailment541 cs a b := by
  have allIff : checkDistinctFiniteUnionSliceEntailment541 cs a b = true ↔
      checkFiniteUnionSliceEntailment541 cs a b = true := by
    unfold checkDistinctFiniteUnionSliceEntailment541 checkFiniteUnionSliceEntailment541
    simp only [List.all_eq_true]
    constructor
    · intro every raw _
      obtain ⟨test,present,agree⟩ := every_flag_assignment_has_an_enumerated_copy_on_the_given_roster541
        (finiteUnionQueryRoster541 cs a b).eraseDups raw
      rw [← union_query_depends_only_on_written_flag_names541 cs a b
        (fun n h => agree n (by simpa using h))]
      exact every test present
    · intro every raw _
      obtain ⟨test,present,agree⟩ := every_flag_assignment_has_an_enumerated_copy_on_the_given_roster541
        (finiteUnionQueryRoster541 cs a b) raw
      rw [← union_query_depends_only_on_written_flag_names541 cs a b agree]
      exact every test present
  cases h₁ : checkDistinctFiniteUnionSliceEntailment541 cs a b <;>
    cases h₂ : checkFiniteUnionSliceEntailment541 cs a b <;> simp_all

theorem enumerated_union_flag_count_is_exponential_in_passed_names541 (ns : List Nat) :
    (enumerateUnionFlags541 ns).length = 2 ^ ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have double (xs : List UnionRowFlags541) :
        (xs.flatMap (fun bits => [overwriteUnionFlag541 bits n false,
          overwriteUnionFlag541 bits n true])).length = xs.length * 2 := by
      induction xs <;> simp_all [List.flatMap, Nat.add_comm]
      omega
    simp [enumerateUnionFlags541, double, ih, Nat.pow_succ]

theorem deduplicated_union_checker_enumerates_once_per_distinct_written_name541
    (cs : List UnionRowConstraint541) (a b : RowTerm Nat) :
    (enumerateUnionFlags541 (finiteUnionQueryRoster541 cs a b).eraseDups).length =
      2 ^ (finiteUnionQueryRoster541 cs a b).eraseDups.length :=
  enumerated_union_flag_count_is_exponential_in_passed_names541 _

end Yulang.G21OriginalKind535
