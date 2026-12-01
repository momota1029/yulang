import Yulang.GeneralDeclarativeI65I74G21UnionFiniteValuations541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

def unionFlagImplies541 (p q : Bool) : Bool := if p then q else true

theorem checking_flag_implication_is_exact541 (p q : Bool) :
    unionFlagImplies541 p q = true ↔ (p = true → q = true) := by
  cases p <;> cases q <;> decide

def checkUnionRowPremises541 (cs : List UnionRowConstraint541) (bits : UnionRowFlags541) :=
  cs.all (fun c => unionFlagImplies541 (evalWrittenRowFlags541 bits c.1) (evalWrittenRowFlags541 bits c.2))

theorem finite_union_premise_table_checks_actual_flag_modelhood541
    (cs : List UnionRowConstraint541) (bits : UnionRowFlags541) :
    checkUnionRowPremises541 cs bits = true ↔ ModelsUnionRowFlags541 cs bits := by
  unfold checkUnionRowPremises541 ModelsUnionRowFlags541
  rw [List.all_eq_true]
  exact forall_congr' (fun c => forall_congr' (fun _ => checking_flag_implication_is_exact541 _ _))

def unionConstraintFlagRoster541 (cs : List UnionRowConstraint541) : List Nat :=
  cs.flatMap (fun c => writtenRowFlagRoster541 c.1 ++ writtenRowFlagRoster541 c.2)

def finiteUnionQueryRoster541 (cs : List UnionRowConstraint541) (a b : RowTerm Nat) : List Nat :=
  unionConstraintFlagRoster541 cs ++ (writtenRowFlagRoster541 a ++ writtenRowFlagRoster541 b)

def testUnionQueryOnFlags541 (cs : List UnionRowConstraint541) (a b : RowTerm Nat)
    (bits : UnionRowFlags541) : Bool :=
  unionFlagImplies541 (checkUnionRowPremises541 cs bits && evalWrittenRowFlags541 bits a)
    (evalWrittenRowFlags541 bits b)

theorem checking_one_finite_union_query_is_exact_for_its_flag_assignment541
    (cs : List UnionRowConstraint541) (a b : RowTerm Nat) (bits : UnionRowFlags541) :
    testUnionQueryOnFlags541 cs a b bits = true ↔
      (ModelsUnionRowFlags541 cs bits → evalWrittenRowFlags541 bits a = true →
        evalWrittenRowFlags541 bits b = true) := by
  rw [testUnionQueryOnFlags541,checking_flag_implication_is_exact541,Bool.and_eq_true,
    finite_union_premise_table_checks_actual_flag_modelhood541]
  exact and_imp

def checkFiniteUnionSliceEntailment541 (cs : List UnionRowConstraint541) (a b : RowTerm Nat) : Bool :=
  (enumerateUnionFlags541 (finiteUnionQueryRoster541 cs a b)).all (testUnionQueryOnFlags541 cs a b)

/-- An executable exact query for finite original union constraints in the
pure row slice. This is not a new checker for the full original Fits. -/
theorem finite_union_checker_is_exact_under_all_real_assignments_of_the_pure_slice541
    (cs : List UnionRowConstraint541) (a b : RowTerm Nat) :
    checkFiniteUnionSliceEntailment541 cs a b = true ↔
      ∀ m : AuthoredAssignment541, ModelsActualUnionSlice541 cs m →
        Common.rowLe (a.eval CommonNominalFullCarrier.model m) (b.eval CommonNominalFullCarrier.model m) := by
  rw [arbitrary_union_constraints_reduce_actual_slice_entailment_to_boolean_implications541]
  unfold checkFiniteUnionSliceEntailment541
  rw [List.all_eq_true]
  constructor
  · intro all bits fit prem
    obtain ⟨test,member,agree⟩ :=
      every_flag_assignment_has_an_enumerated_copy_on_the_given_roster541 (finiteUnionQueryRoster541 cs a b) bits
    have testA := flags_agreeing_on_a_written_row_roster_compute_its_same_truth_value541 a
      (fun n h => agree n (List.mem_append_right _ (List.mem_append_left _ h)))
    have testB := flags_agreeing_on_a_written_row_roster_compute_its_same_truth_value541 b
      (fun n h => agree n (List.mem_append_right _ (List.mem_append_right _ h)))
    have testFit : ModelsUnionRowFlags541 cs test := by
      intro c att lhs
      have left := flags_agreeing_on_a_written_row_roster_compute_its_same_truth_value541 c.1
        (fun n h => agree n (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c,att,List.mem_append_left _ h⟩)))
      have right := flags_agreeing_on_a_written_row_roster_compute_its_same_truth_value541 c.2
        (fun n h => agree n (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c,att,List.mem_append_right _ h⟩)))
      rw [right]
      exact fit c att (left.symm.trans lhs)
    have good := (checking_one_finite_union_query_is_exact_for_its_flag_assignment541 cs a b test).mp (all test member)
    exact testB.symm.trans (good testFit (testA.trans prem))
  · intro every test _
    exact (checking_one_finite_union_query_is_exact_for_its_flag_assignment541 cs a b test).mpr
      (fun fit premise => every test fit premise)

end Yulang.G21OriginalKind535
