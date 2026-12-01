import Yulang.GeneralDeclarativeI65I74G07ResidualMaskTypedFixture512
import Yulang.GeneralDeclarativeI65I74ResidualWhereReceipt508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CommonRoleCanonicalRows (Row capture)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeRecordSpine330 (Terminal)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeHead320 (byMode)
open GeneralDeclarativeExactDelete337 (subtract congruent)
open CommonNominalFullCarrier (Equivalent)

structure NestedMaskPreview512 where
  rows : Row Expr
  terminal : EndView508

def checkNamedWhereMaskPreview512 {p : FullProblem} (s : SourceLedger502 p)
    (a : OriginalResidualSite508 p) (lo hi : EndpointShape508) (k : G07UseKey508)
    (w : NamedPaths508) (last : List Nat) (lower upper : NestedMaskPreview512) : Bool :=
  checkNamedWhere508 s a lo hi k w &&
    checkNestedTypedRemainder512 lo a.labels last lower.rows lower.terminal &&
    checkNestedTypedRemainder512 hi a.labels last upper.rows upper.terminal

def ExactNestedPreview512 (endpoint : EndpointShape508) (first last : List Nat)
    (view : NestedMaskPreview512) : Prop :=
  Terminal endpoint.ending ∧ view.rows = capture (first++last) endpoint.rows ∧
    view.terminal = authoredEnd508 endpoint.ending

theorem nested_mask_diagnostic_never_substitutes_the_original_named_where_operand512
    {p : FullProblem} (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (lo hi : EndpointShape508) (k : G07UseKey508) (last : List Nat)
    (lower upper : NestedMaskPreview512) :
    (∃ w, checkNamedWhereMaskPreview512 s a lo hi k w last lower upper = true) ↔
      (OriginalNamedSubtraction508 s a lo hi ∧
        (∃ u : OriginalResidualUse508 a, u.key = k ∧ G07WhereInputs508 u)) ∧
      ExactNestedPreview512 lo a.labels last lower ∧ ExactNestedPreview512 hi a.labels last upper := by
  have named := exact_named_where_receipt_targets_the_same_original_child508 s a lo hi k
  have low := nested_typed_remainder_check_has_exactly_original_survivors_and_endpoint_tag512
    lo a.labels last lower.rows lower.terminal
  have high := nested_typed_remainder_check_has_exactly_original_survivors_and_endpoint_tag512
    hi a.labels last upper.rows upper.terminal
  constructor
  · rintro ⟨w,checked⟩
    have bits := (Bool.and_eq_true_iff.mp checked)
    have first := Bool.and_eq_true_iff.mp bits.1
    exact ⟨named.mp ⟨w,first.1⟩,low.mp first.2,high.mp bits.2⟩
  · rintro ⟨why,lb,ub⟩
    obtain ⟨w,original⟩ := named.mpr why
    exact ⟨w,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨original,low.mpr lb⟩,high.mpr ub⟩⟩

theorem second_mask_observes_the_same_original_named_child_operand_in_each_old_mode512
    {p : FullProblem} {s : SourceLedger502 p} {a : OriginalResidualSite508 p}
    {lo hi : EndpointShape508} (named : OriginalNamedSubtraction508 s a lo hi)
    (m : Model) (fit : Fits p.old.state m) (mode : Mode) (last : List Nat) :
    Equivalent (subtract last (m.assignment (byMode (a.frame.names.input a.binder) mode)).1)
      (subtract last (subtract a.labels (m.assignment (byMode a.input mode)).1)) :=
  congruent last (original_named_split_preserves_each_old_actual_capture_in_all_models508 named m fit mode)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
