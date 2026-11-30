import Yulang.GeneralDeclarativeI65I74G21UnionFiniteDecision541

namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

def firstFalseUnionFlag541 (test : UnionRowFlags541 → Bool) :
    List UnionRowFlags541 → Option UnionRowFlags541
  | [] => none
  | b :: bs => if test b then firstFalseUnionFlag541 test bs else some b

theorem first_false_union_flag_is_sound541 (test : UnionRowFlags541 → Bool)
    (bs : List UnionRowFlags541) (b : UnionRowFlags541)
    (h : firstFalseUnionFlag541 test bs = some b) : test b = false := by
  induction bs with
  | nil => simp [firstFalseUnionFlag541] at h
  | cons head tail ih =>
    cases eq : test head with
    | false =>
      have eb : head = b := by simpa [firstFalseUnionFlag541, eq] using h
      exact eb ▸ eq
    | true => exact ih (by simpa [firstFalseUnionFlag541, eq] using h)

theorem first_false_union_flag_none_exact541 (test : UnionRowFlags541 → Bool)
    (bs : List UnionRowFlags541) :
    firstFalseUnionFlag541 test bs = none ↔ bs.all test = true := by
  induction bs with
  | nil => simp [firstFalseUnionFlag541]
  | cons head tail ih => cases eq : test head <;> simp [firstFalseUnionFlag541, eq, ih]

def explainFailedFiniteUnionQuery541 (cs : List UnionRowConstraint541) (a b : RowTerm Nat) :
    Option UnionRowFlags541 :=
  firstFalseUnionFlag541 (testUnionQueryOnFlags541 cs a b)
    (enumerateUnionFlags541 (finiteUnionQueryRoster541 cs a b))

theorem explain_failed_finite_union_query_returns_a_witness541
    (cs : List UnionRowConstraint541) (a b : RowTerm Nat)
    (h : checkFiniteUnionSliceEntailment541 cs a b = false) :
    ∃ bits, explainFailedFiniteUnionQuery541 cs a b = some bits := by
  cases eq : explainFailedFiniteUnionQuery541 cs a b with
  | some bits => exact ⟨bits,rfl⟩
  | none =>
    unfold explainFailedFiniteUnionQuery541 at eq
    have yes := (first_false_union_flag_none_exact541 _ _).mp eq
    change checkFiniteUnionSliceEntailment541 cs a b = true at yes
    rw [h] at yes
    cases yes

theorem computed_failed_finite_union_query_gives_actual_countermodel541
    (cs : List UnionRowConstraint541) (a b : RowTerm Nat) (bits : UnionRowFlags541)
    (h : explainFailedFiniteUnionQuery541 cs a b = some bits) :
    ModelsActualUnionSlice541 cs (authoredFlagProbe541 bits) ∧
      ¬ Common.rowLe (a.eval CommonNominalFullCarrier.model (authoredFlagProbe541 bits))
          (b.eval CommonNominalFullCarrier.model (authoredFlagProbe541 bits)) := by
  have fail := first_false_union_flag_is_sound541 _ _ _ h
  have bitsFail : (checkUnionRowPremises541 cs bits && evalWrittenRowFlags541 bits a) = true ∧
      evalWrittenRowFlags541 bits b = false := by
    change unionFlagImplies541 (checkUnionRowPremises541 cs bits && evalWrittenRowFlags541 bits a)
      (evalWrittenRowFlags541 bits b) = false at fail
    cases lhs : (checkUnionRowPremises541 cs bits && evalWrittenRowFlags541 bits a) <;>
      simp_all [unionFlagImplies541]
  have both := bitsFail.1
  rw [Bool.and_eq_true] at both
  obtain ⟨fit, seen⟩ := both
  have exactBits (n : Nat) :
      bits n = true ↔ (authoredFlagProbe541 bits n).2 authoredProbeOccurrence541 := by
    simp [authoredFlagProbe541]
  refine ⟨every_fitting_flag_assignment_lifts_to_an_actual_union_slice_model541
    ((finite_union_premise_table_checks_actual_flag_modelhood541 _ _).mp fit), ?_⟩
  intro includes
  have hb := (written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 bits _ _ exactBits b).mpr
    (includes authoredProbeOccurrence541
      ((written_row_flags_agree_with_actual_rows_at_any_one_occurrence541 bits _ _ exactBits a).mp seen))
  rw [bitsFail.2] at hb
  cases hb

private def A : RowTerm Nat := .var 0
private def B : RowTerm Nat := .var 1
private def C : RowTerm Nat := .var 2
private def D : RowTerm Nat := .var 3

theorem includes_union_without_including_either_branch541 :
    checkFiniteUnionSliceEntailment541 [(A,.join B C)] A B = false ∧
    checkFiniteUnionSliceEntailment541 [(A,.join B C)] A C = false := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem query_through_both_union_branches_computes_true541 :
    checkFiniteUnionSliceEntailment541 [(A,.join B C),(B,D),(C,D)] A D = true := by decide

end Yulang.G21OriginalKind535
