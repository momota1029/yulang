import Yulang.GeneralDeclarativeI65I74G21LiteralValueAtomErasure543

namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm RowTerm)

def rowHasNoWrittenVariables543 : RowTerm Nat → Bool
  | .var _ => false
  | .empty => true
  | .join a b => rowHasNoWrittenVariables543 a && rowHasNoWrittenVariables543 b

def valueHasNoWrittenRowVariables543 : TyTerm Nat → Bool
  | .var _ | .base _ | .bottom | .top | .emptyRecord | .exactEmpty => true
  | .required _ a | .variant _ a => valueHasNoWrittenRowVariables543 a
  | .union a b | .inter a b | .pair a b | .record _ a b | .recordDefault _ a b =>
    valueHasNoWrittenRowVariables543 a && valueHasNoWrittenRowVariables543 b
  | .arrow a ea b eb => valueHasNoWrittenRowVariables543 a && valueHasNoWrittenRowVariables543 b &&
    rowHasNoWrittenVariables543 ea && rowHasNoWrittenVariables543 eb

theorem a_row_without_written_variables_evaluates_independently_of_all_assignments543
    (a b : AuthoredAssignment541) (r : RowTerm Nat) (no : rowHasNoWrittenVariables543 r = true) :
    r.eval CommonNominalFullCarrier.model a = r.eval CommonNominalFullCarrier.model b := by
  induction r with
  | empty => rfl
  | var n => cases no
  | join l r hl hr =>
    simp only [rowHasNoWrittenVariables543, Bool.and_eq_true] at no
    simp only [RowTerm.eval,hl no.1,hr no.2]

/-- Variable nodes may contain arbitrary concrete full values, including embedded
rows. We preserve the entire value component, not a syntax erasure of that value. -/
theorem a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543
    (a b : AuthoredAssignment541) (same : ∀ n, (a n).1 = (b n).1)
    (t : TyTerm Nat) (no : valueHasNoWrittenRowVariables543 t = true) :
    t.eval CommonNominalFullCarrier.model a = t.eval CommonNominalFullCarrier.model b := by
  induction t
  case var n => exact same n
  case arrow ar ea re er ihA ihB =>
    simp only [valueHasNoWrittenRowVariables543, Bool.and_eq_true] at no
    obtain ⟨⟨⟨ha,hb⟩,hea⟩,heb⟩ := no
    simp only [TyTerm.eval,ihA ha,ihB hb,
      a_row_without_written_variables_evaluates_independently_of_all_assignments543 a b ea hea,
      a_row_without_written_variables_evaluates_independently_of_all_assignments543 a b er heb]
  all_goals simp_all only [valueHasNoWrittenRowVariables543, Bool.and_eq_true, TyTerm.eval]

theorem explicit_assignment_value_variables_do_not_alone_make_an_atom_row_dependent543 :
    valueHasNoWrittenRowVariables543 (.record 19 (.var 0) .emptyRecord) = true ∧
    valueHasNoWrittenRowVariables543
      (.arrow (.var 0) (.join .empty .empty) (.base .int) .empty) = true ∧
    valueHasNoWrittenRowVariables543
      (.arrow (.var 0) .empty (.base .int) (.join (.var 1) .empty)) = false := by decide

end Yulang.G21OriginalKind535
