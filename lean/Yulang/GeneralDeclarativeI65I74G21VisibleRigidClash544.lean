import Yulang.GeneralDeclarativeI65I74G21MixedVisibleSeedFrame544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeI65 (State Fits)

inductive VisibleRigidHead544 where
  | scalar (b : Inference.Base)
  | tag (code label : Nat)
  deriving DecidableEq

def visibleActualHead544 : CommonNominalFullCarrier.Ty → VisibleRigidHead544
  | .base b => .scalar b
  | .bottom => .tag 0 0
  | .top => .tag 1 0
  | .union .. => .tag 2 0
  | .inter .. => .tag 3 0
  | .pair .. => .tag 4 0
  | .emptyRecord => .tag 5 0
  | .exactEmpty => .tag 6 0
  | .record n .. => .tag 7 n
  | .recordDefault n .. => .tag 8 n
  | .variant n .. => .tag 9 n
  | .arrow .. => .tag 10 0
  | .float => .tag 11 0
  | .mask .. => .tag 12 0
  | .nominal n .. => .tag 13 n

def writtenVisibleHead544 : TyTerm Nat → Option VisibleRigidHead544
  | .var _ => none
  | .base b => some (.scalar b)
  | .bottom => some (.tag 0 0)
  | .top => some (.tag 1 0)
  | .union .. => some (.tag 2 0)
  | .inter .. => some (.tag 3 0)
  | .pair .. => some (.tag 4 0)
  | .emptyRecord => some (.tag 5 0)
  | .exactEmpty => some (.tag 6 0)
  | .record n .. | .required n .. => some (.tag 7 n)
  | .recordDefault n .. => some (.tag 8 n)
  | .variant n .. => some (.tag 9 n)
  | .arrow .. => some (.tag 10 0)

theorem a_written_rigid_value_head_is_the_same_for_every_original_assignment544
    {a : TyTerm Nat} {key : VisibleRigidHead544} (h : writtenVisibleHead544 a = some key)
    (m : AuthoredAssignment541) :
    visibleActualHead544 (a.eval CommonNominalFullCarrier.model m) = key := by
  cases a <;> simp_all [writtenVisibleHead544,visibleActualHead544,TyTerm.eval,
    CommonNominalFullCarrier.model,CommonNominalFullCarrier.required,CommonNominalFullCarrier.record,
    CommonNominalFullCarrier.recordDefault,CommonNominalFullCarrier.variant,
    CommonNominalFullCarrier.pair,CommonNominalFullCarrier.arrow]

def hasRigidVisibleValueClash544 (p : TyTerm Nat × TyTerm Nat) : Bool :=
  match writtenVisibleHead544 p.1, writtenVisibleHead544 p.2 with
  | some a,some b => decide (a ≠ b)
  | _,_ => false

theorem a_rigid_visible_value_clash_has_no_original_literal_equality544
    {p : TyTerm Nat × TyTerm Nat} (bad : hasRigidVisibleValueClash544 p = true)
    (m : AuthoredAssignment541) : ¬ sameActualAuthoredValue544 p.1 p.2 m := by
  unfold hasRigidVisibleValueClash544 at bad
  cases e1 : writtenVisibleHead544 p.1 <;> cases e2 : writtenVisibleHead544 p.2 <;> simp_all
  rename_i l r
  intro same
  have eq := congrArg visibleActualHead544 same
  rw [a_written_rigid_value_head_is_the_same_for_every_original_assignment544 e1 m,
    a_written_rigid_value_head_is_the_same_for_every_original_assignment544 e2 m] at eq
  exact bad eq

theorem retained_rigid_visible_clash_proves_there_is_no_original_fitting_model544
    {s : State} {rs kept vis}
    (compiled : compileMixedVisibleUnionFrame544 s = some (rs,kept,vis))
    (bad : vis.any hasRigidVisibleValueClash544 = true) : ¬ ∃ m, Fits s m := by
  obtain ⟨p,seen,bad⟩ := List.any_eq_true.mp bad
  rintro ⟨m,h⟩
  exact a_rigid_visible_value_clash_has_no_original_literal_equality544 bad m.assignment
    ((every_original_fit_yields_a_seed_with_real_visible_equations_and_the_exact_row_slice544 compiled h).1.2 p seen)

end Yulang.G21OriginalKind535
