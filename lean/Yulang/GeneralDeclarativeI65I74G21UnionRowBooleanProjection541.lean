import Yulang.GeneralDeclarativeI65I74G21AuthoredUnionSupport541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

abbrev UnionRowConstraint541 := RowTerm Nat × RowTerm Nat
abbrev UnionRowFlags541 := Nat → Bool

def evalWrittenRowFlags541 (bits : UnionRowFlags541) : RowTerm Nat → Bool
  | .empty => false
  | .var n => bits n
  | .join a b => evalWrittenRowFlags541 bits a || evalWrittenRowFlags541 bits b

def ModelsUnionRowFlags541 (cs : List UnionRowConstraint541) (bits : UnionRowFlags541) : Prop :=
  ∀ c ∈ cs, evalWrittenRowFlags541 bits c.1 = true → evalWrittenRowFlags541 bits c.2 = true

def ModelsActualUnionSlice541 (cs : List UnionRowConstraint541) (m : AuthoredAssignment541) : Prop :=
  ∀ c ∈ cs, Common.rowLe (c.1.eval CommonNominalFullCarrier.model m)
    (c.2.eval CommonNominalFullCarrier.model m)

theorem written_row_flags_agree_with_actual_rows_at_any_one_occurrence541
    (bits : UnionRowFlags541) (m : AuthoredAssignment541) (k : Common.Occurrence)
    (exactBits : ∀ n, bits n = true ↔ (m n).2 k) (r : RowTerm Nat) :
    evalWrittenRowFlags541 bits r = true ↔ r.eval CommonNominalFullCarrier.model m k := by
  induction r with
  | empty => simp [evalWrittenRowFlags541,RowTerm.eval,CommonNominalFullCarrier.model,Common.rowEmpty]
  | var n => exact exactBits n
  | join a b ihA ihB =>
    change (evalWrittenRowFlags541 bits a || evalWrittenRowFlags541 bits b) = true ↔
      a.eval CommonNominalFullCarrier.model m k ∨ b.eval CommonNominalFullCarrier.model m k
    rw [Bool.or_eq_true,ihA,ihB]

theorem every_written_union_is_false_in_the_zero_flag_assignment541 (r : RowTerm Nat) :
    evalWrittenRowFlags541 (fun _ => false) r = false := by
  induction r <;> simp_all [evalWrittenRowFlags541]

def authoredFlagProbe541 (bits : UnionRowFlags541) : AuthoredAssignment541 :=
  fun n => (.base .int,fun k => bits n = true ∧ k = authoredProbeOccurrence541)

theorem every_fitting_flag_assignment_lifts_to_an_actual_union_slice_model541
    {cs : List UnionRowConstraint541} {bits : UnionRowFlags541}
    (fits : ModelsUnionRowFlags541 cs bits) :
    ModelsActualUnionSlice541 cs (authoredFlagProbe541 bits) := by
  intro c authored x seen
  by_cases here : x = authoredProbeOccurrence541
  · subst x
    have related (n : Nat) :
        bits n = true ↔ (authoredFlagProbe541 bits n).2 authoredProbeOccurrence541 := by
      simp [authoredFlagProbe541]
    exact (written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 bits _ _ related c.2).mp
      (fits c authored ((written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 bits _ _ related c.1).mpr seen))
  · have related (n : Nat) : (false = true) ↔ (authoredFlagProbe541 bits n).2 x := by
      simp [authoredFlagProbe541,here]
    have impossible := (written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 (fun _ => false) _ _
      related c.1).mpr seen
    rw [every_written_union_is_false_in_the_zero_flag_assignment541] at impossible
    cases impossible

theorem actual_model_flags_at_an_occurrence_satisfy_all_original_union_atoms541
    {cs : List UnionRowConstraint541} {m : AuthoredAssignment541}
    (fits : ModelsActualUnionSlice541 cs m) (k : Common.Occurrence)
    {bits : UnionRowFlags541} (exactBits : ∀ n, bits n = true ↔ (m n).2 k) :
    ModelsUnionRowFlags541 cs bits := by
  intro c member premise
  exact (written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 bits m k exactBits c.2).mpr
    (fits c member k ((written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 bits m k exactBits c.1).mp premise))

theorem arbitrary_union_constraints_reduce_actual_slice_entailment_to_boolean_implications541
    (cs : List UnionRowConstraint541) (a b : RowTerm Nat) :
    (∀ m : AuthoredAssignment541, ModelsActualUnionSlice541 cs m →
      Common.rowLe (a.eval CommonNominalFullCarrier.model m) (b.eval CommonNominalFullCarrier.model m)) ↔
    ∀ bits : UnionRowFlags541, ModelsUnionRowFlags541 cs bits →
      evalWrittenRowFlags541 bits a = true → evalWrittenRowFlags541 bits b = true := by
  constructor
  · intro full bits fit premise
    let m := authoredFlagProbe541 bits
    have exactBits (n) : bits n = true ↔ (m n).2 authoredProbeOccurrence541 := by simp [m,authoredFlagProbe541]
    exact (written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 bits m _ exactBits b).mpr
      (full m (every_fitting_flag_assignment_lifts_to_an_actual_union_slice_model541 fit) _
        ((written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 bits m _ exactBits a).mp premise))
  · intro finite m fit k premise
    classical
    let bits : UnionRowFlags541 := fun n => decide ((m n).2 k)
    have exactBits (n) : bits n = true ↔ (m n).2 k := by simp [bits]
    exact (written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 bits m k exactBits b).mp
      (finite bits (actual_model_flags_at_an_occurrence_satisfy_all_original_union_atoms541 fit k exactBits)
        ((written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 bits m k exactBits a).mpr premise))

end Yulang.G21OriginalKind535
