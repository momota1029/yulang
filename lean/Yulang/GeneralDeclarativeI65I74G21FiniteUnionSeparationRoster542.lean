import Yulang.GeneralDeclarativeI65I74G21UnionSimultaneousWitness542
import Yulang.GeneralDeclarativeI65I74G21UnionDistinctRoster541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

def allUnionQueryNames542 (cs qs : List UnionRowConstraint541) : List Nat :=
  (unionConstraintFlagRoster541 (cs ++ qs)).eraseDups

theorem every_written_name_of_a_listed_query_is_in_the_common_roster542
    (cs qs : List UnionRowConstraint541) {a b : RowTerm Nat} (member : (a,b) ∈ qs)
    {n : Nat} (needed : n ∈ finiteUnionQueryRoster541 cs a b) :
    n ∈ allUnionQueryNames542 cs qs := by
  apply List.mem_eraseDups.mpr
  change n ∈ unionConstraintFlagRoster541 cs ++
    (writtenRowFlagRoster541 a ++ writtenRowFlagRoster541 b) at needed
  rcases List.mem_append.mp needed with base | query
  · obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp base
    exact List.mem_flatMap.mpr ⟨c,List.mem_append_left _ hc,h⟩
  · exact List.mem_flatMap.mpr ⟨(a,b),List.mem_append_right _ member,query⟩

def commonFittingUnionValuations542 (cs qs : List UnionRowConstraint541) : List UnionRowFlags541 :=
  (enumerateUnionFlags541 (allUnionQueryNames542 cs qs)).filter (checkUnionRowPremises541 cs)

def commonUnionFlagAt542 (cs qs : List UnionRowConstraint541) (i : Nat) : UnionRowFlags541 :=
  ((commonFittingUnionValuations542 cs qs)[i]?).getD (fun _ => false)

theorem every_index_of_the_common_union_flag_table_satisfies_the_original_constraints542
    (cs qs : List UnionRowConstraint541) (i : Nat) :
    ModelsUnionRowFlags541 cs (commonUnionFlagAt542 cs qs i) := by
  unfold commonUnionFlagAt542
  cases found : (commonFittingUnionValuations542 cs qs)[i]? with
  | none => exact zero_flags_always_satisfy_all_pure_union_premises542 cs
  | some v =>
    have h : v ∈ (enumerateUnionFlags541 (allUnionQueryNames542 cs qs)).filter
        (checkUnionRowPremises541 cs) := List.mem_of_getElem? found
    exact (finite_union_premise_table_checks_actual_flag_modelhood541 _ _).mp (List.mem_filter.mp h).2

def oneActualUnionSeparatingAssignment542 (cs qs : List UnionRowConstraint541) : AuthoredAssignment541 :=
  storedUnionFlagFamily542 (commonUnionFlagAt542 cs qs)

theorem the_one_common_union_separator_satisfies_all_actual_written_premises542
    (cs qs : List UnionRowConstraint541) :
    ModelsActualUnionSlice541 cs (oneActualUnionSeparatingAssignment542 cs qs) :=
  coordinate_flag_fits_combine_into_one_actual_union_model542 cs _
    (every_index_of_the_common_union_flag_table_satisfies_the_original_constraints542 cs qs)

theorem one_concrete_union_model_simultaneously_refutes_every_listed_false_query542
    (cs qs : List UnionRowConstraint541) {a b : RowTerm Nat} (listed : (a,b) ∈ qs)
    (no : checkFiniteUnionSliceEntailment541 cs a b = false) :
    ¬ Common.rowLe (a.eval CommonNominalFullCarrier.model (oneActualUnionSeparatingAssignment542 cs qs))
      (b.eval CommonNominalFullCarrier.model (oneActualUnionSeparatingAssignment542 cs qs)) := by
  obtain ⟨bits,found⟩ := explain_failed_finite_union_query_returns_a_witness541 cs a b no
  have test := first_false_union_flag_is_sound541 _ _ _ found
  obtain ⟨v,inTable,agree⟩ := every_flag_assignment_has_an_enumerated_copy_on_the_given_roster541
    (allUnionQueryNames542 cs qs) bits
  have h : testUnionQueryOnFlags541 cs a b v = false := by
    rw [union_query_depends_only_on_written_flag_names541 cs a b
      (fun n nm => agree n (every_written_name_of_a_listed_query_is_in_the_common_roster542 cs qs listed nm))]
    exact test
  obtain ⟨fit,left,right⟩ := every_computed_false_union_test_is_a_model_with_a_failing_occurrence542 cs a b v h
  have vh : v ∈ commonFittingUnionValuations542 cs qs :=
    List.mem_filter.mpr ⟨inTable,(finite_union_premise_table_checks_actual_flag_modelhood541 _ _).mpr fit⟩
  obtain ⟨i,lookup⟩ := List.getElem?_of_mem vh
  have atI : commonUnionFlagAt542 cs qs i = v := by simp [commonUnionFlagAt542,lookup]
  exact any_violating_member_flag_refutes_the_same_inclusion_in_the_combined_model542
    (commonUnionFlagAt542 cs qs) i a b (by simpa [atI] using left) (by simpa [atI] using right)

end Yulang.G21OriginalKind535
