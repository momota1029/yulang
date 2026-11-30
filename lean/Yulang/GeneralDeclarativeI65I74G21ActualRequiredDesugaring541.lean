import Yulang.GeneralDeclarativeI65I74G21LiteralValueSyntax541
import Yulang.CommonNominalFullModel

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm Comp)

/-- Expand the known, actual constructor abbreviation only. In particular
do not flatten unions, rewrite by mutual subtyping, or alter nested rows. -/
def desugarRequiredValue541 : TyTerm Nat → TyTerm Nat
  | .var n => .var n
  | .base b => .base b
  | .bottom => .bottom
  | .top => .top
  | .union a b => .union (desugarRequiredValue541 a) (desugarRequiredValue541 b)
  | .inter a b => .inter (desugarRequiredValue541 a) (desugarRequiredValue541 b)
  | .pair a b => .pair (desugarRequiredValue541 a) (desugarRequiredValue541 b)
  | .emptyRecord => .emptyRecord
  | .exactEmpty => .exactEmpty
  | .required n a => .record n (desugarRequiredValue541 a) .emptyRecord
  | .recordDefault n a b => .recordDefault n (desugarRequiredValue541 a) (desugarRequiredValue541 b)
  | .record n a b => .record n (desugarRequiredValue541 a) (desugarRequiredValue541 b)
  | .variant n a => .variant n (desugarRequiredValue541 a)
  | .arrow a ea b eb => .arrow (desugarRequiredValue541 a) ea (desugarRequiredValue541 b) eb

theorem required_desugaring_preserves_literal_evaluation_in_the_actual_full_carrier541
    (ρ : Nat → Comp CommonNominalFullCarrier.model) (t : TyTerm Nat) :
    (desugarRequiredValue541 t).eval CommonNominalFullCarrier.model ρ =
      t.eval CommonNominalFullCarrier.model ρ := by
  induction t <;> simp_all [desugarRequiredValue541,TyTerm.eval,
    CommonNominalFullCarrier.model,CommonNominalFullCarrier.required]

theorem two_different_written_required_forms_can_be_the_same_actual_value_in_every_assignment541
    (name : Nat) (p : TyTerm Nat) :
    sameWrittenValue541 (.required name p) (.record name p .emptyRecord) = false ∧
    ∀ ρ : Nat → Comp CommonNominalFullCarrier.model,
      (TyTerm.required name p).eval CommonNominalFullCarrier.model ρ =
        (TyTerm.record name p .emptyRecord).eval CommonNominalFullCarrier.model ρ := by
  constructor
  · cases h : sameWrittenValue541 (.required name p) (.record name p .emptyRecord)
    · rfl
    · have impossible :=
        (same_written_value_checks_literal_source_identity_not_semantic_inclusion541 _ _).mp h
      cases impossible
  · intro ρ
    rfl

theorem required_desugaring_never_uses_mutual_subtyping_to_identify_distinct_union_structure541 :
    sameWrittenValue541 (desugarRequiredValue541 (.base .int))
      (desugarRequiredValue541 (.union (.base .int) (.base .int))) = false := by
  decide +kernel

end Yulang.G21OriginalKind535
