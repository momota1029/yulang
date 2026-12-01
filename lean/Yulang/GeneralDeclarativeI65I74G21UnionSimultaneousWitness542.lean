import Yulang.GeneralDeclarativeI65I74G21UnionConstructiveCountermodel541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

def storedUnionFlagFamily542 (valuations : Nat → UnionRowFlags541) : AuthoredAssignment541 :=
  fun n => (.base .int, fun k => valuations k.1 n = true)

theorem coordinate_flag_fits_combine_into_one_actual_union_model542
    (cs : List UnionRowConstraint541) (valuations : Nat → UnionRowFlags541)
    (good : ∀ i, ModelsUnionRowFlags541 cs (valuations i)) :
    ModelsActualUnionSlice541 cs (storedUnionFlagFamily542 valuations) := by
  intro c hm k occurrence
  have exactFlags n : valuations k.1 n = true ↔
      ((storedUnionFlagFamily542 valuations) n).2 k := Iff.rfl
  have left := (written_row_flags_agree_with_actual_rows_at_any_one_occurrence541
    (valuations k.1) _ k exactFlags c.1).mpr occurrence
  exact (written_row_flags_agree_with_actual_rows_at_any_one_occurrence541
    (valuations k.1) _ k exactFlags c.2).mp (good k.1 c hm left)

theorem any_violating_member_flag_refutes_the_same_inclusion_in_the_combined_model542
    (valuations : Nat → UnionRowFlags541) (i : Nat) (a b : RowTerm Nat)
    (left : evalWrittenRowFlags541 (valuations i) a = true)
    (right : evalWrittenRowFlags541 (valuations i) b = false) :
    ¬ Common.rowLe (a.eval CommonNominalFullCarrier.model (storedUnionFlagFamily542 valuations))
      (b.eval CommonNominalFullCarrier.model (storedUnionFlagFamily542 valuations)) := by
  intro incl
  let k : Common.Occurrence := (i,[])
  have exactFlags n : valuations i n = true ↔ ((storedUnionFlagFamily542 valuations) n).2 k := Iff.rfl
  have hit := (written_row_flags_agree_with_actual_rows_at_any_one_occurrence541
    (valuations i) _ k exactFlags a).mp left
  have yes := (written_row_flags_agree_with_actual_rows_at_any_one_occurrence541
    (valuations i) _ k exactFlags b).mpr (incl k hit)
  rw [right] at yes
  cases yes

theorem every_computed_false_union_test_is_a_model_with_a_failing_occurrence542
    (cs : List UnionRowConstraint541) (a b : RowTerm Nat) (bits : UnionRowFlags541)
    (fail : testUnionQueryOnFlags541 cs a b bits = false) :
    ModelsUnionRowFlags541 cs bits ∧ evalWrittenRowFlags541 bits a = true ∧
      evalWrittenRowFlags541 bits b = false := by
  have h : (checkUnionRowPremises541 cs bits && evalWrittenRowFlags541 bits a) = true ∧
      evalWrittenRowFlags541 bits b = false := by
    change unionFlagImplies541 (checkUnionRowPremises541 cs bits && evalWrittenRowFlags541 bits a)
      (evalWrittenRowFlags541 bits b) = false at fail
    cases lhs : (checkUnionRowPremises541 cs bits && evalWrittenRowFlags541 bits a) <;>
      simp_all [unionFlagImplies541]
  have both := h.1
  rw [Bool.and_eq_true] at both
  exact ⟨(finite_union_premise_table_checks_actual_flag_modelhood541 _ _).mp both.1,both.2,h.2⟩

theorem zero_flags_always_satisfy_all_pure_union_premises542 (cs : List UnionRowConstraint541) :
    ModelsUnionRowFlags541 cs (fun _ => false) := by
  intro c _ h
  rw [every_written_union_is_false_in_the_zero_flag_assignment541] at h
  cases h

end Yulang.G21OriginalKind535
