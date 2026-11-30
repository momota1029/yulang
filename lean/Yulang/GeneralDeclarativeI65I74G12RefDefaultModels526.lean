import Yulang.GeneralDeclarativeI65I74G12RefDefaultFixture526
import Yulang.GeneralDeclarativeI65I74MixedFixedCompanion442

set_option maxHeartbeats 69000000
set_option maxRecDepth 59000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open OriginalExplicit525
open RetainedFull445 (FullProblem liftProblem)
open CommonNominalFullCarrier (Ty Equivalent nominal subtype_trans)
open GeneralNominalCenteredHeadMatExpressions (Expr value)
open GeneralDeclarativeHead320 (environment)
open ResidualScope508 (actualWriteEquation509 appendExactRows509 decodeRowWrite509)
open MixedFixed442 (two_kind_ref_equivalent_iff442)

def refDefaultState526 : I72.State := ⟨positionalRefDefaultCore526,⟨fun _ _ _ _ => none⟩⟩
def refDefaultProblem526 : FullProblem := liftProblem ⟨refDefaultState526,positionalRefDefaultReq526⟩

def refDefaultModel526 (e : Common.Row) (v t : Ty) : I72.Model :=
  ⟨fun n => (if n = 22 then v else if n = 85 then t else .base .int,
    if n = 12 then e else Common.rowEmpty),fun _ => none,fun _ => none⟩
def actualRefDefaultTy526 (e : Common.Row) (v : Ty) : Ty := nominal 5 [.inr e,.inl v]

theorem the_two_original_actual_centers_and_target_can_vary_independently_before_the_default_write526
    (e : Common.Row) (v t : Ty) :
    FitsFull refDefaultProblem526.state (refDefaultModel526 e v t) := by
  apply (fits_iff_fitsFull_liftState refDefaultState526 _).mp
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩ <;> intro x noneAt <;> cases noneAt

theorem actual_role_default_rhs_reads_row_from_first_center_and_value_from_second_in_the_same_model526
    (e : Common.Row) (v t : Ty) :
    actualWriteEquation509 (refDefaultModel526 e v t) expectedPositionalRefDefault526 =
      some (85,actualRefDefaultTy526 e v) := rfl

theorem actual_retained_default_holds_exactly_when_both_positional_kinds_fix_the_original_target526 :
    let enriched := enrichFullProblem525 refDefaultProblem526 (sourceOutputAtlas526 positionalRefDefaultFrame526)
    ∃ rows : List (RetainedEquation enriched.old.state),
      rows.map decodeRowWrite509 = [expectedPositionalRefDefault526] ∧
      ∀ (e : Common.Row) (v t : Ty),
        FitsFull (appendExactRows509 enriched rows).state (refDefaultModel526 e v t) ↔
        Equivalent t (actualRefDefaultTy526 e v) := by
  have source : ExactAuthoredOutputTape526 positionalRefDefaultFrame526 [expectedPositionalRefDefault526] :=
    (output_tape_checker_does_not_replace_a_body_name_target_or_output_position526 ..).mp
      actual_role_default_uses_two_distinct_kinds_and_original_positional_centers526.1
  obtain ⟨rows,code,exact⟩ := authored_default_and_explicit_rows_are_exactly_the_constraints_added_after_selection526
    (p := refDefaultProblem526) positionalRefDefaultFrame526 positionalRefDefaultIdent526 _ source
  refine ⟨rows,code,?_⟩
  intro e v t
  rw [exact]
  constructor
  · rintro ⟨_,sees⟩
    obtain ⟨y,out,fits⟩ := sees expectedPositionalRefDefault526 List.mem_cons_self
    have h : y = actualRefDefaultTy526 e v := congrArg Prod.snd (Option.some.inj
      (out.symm.trans (actual_role_default_rhs_reads_row_from_first_center_and_value_from_second_in_the_same_model526 e v t)))
    subst y
    exact fits
  · intro right
    refine ⟨the_two_original_actual_centers_and_target_can_vary_independently_before_the_default_write526 e v t,?_⟩
    intro w here
    obtain rfl := List.mem_singleton.mp here
    exact ⟨actualRefDefaultTy526 e v,rfl,right⟩

theorem no_ordinary_default_expression_can_depend_on_actual_row_only_variation526
    (e f : Common.Row) (v t : Ty) (different : e ≠ f) :
    ¬ ∃ rhs : Expr, (∀ x : Common.Row,
      Equivalent (value (environment (refDefaultModel526 x v t).assignment) .actual rhs) (actualRefDefaultTy526 x v)) := by
  rintro ⟨term,all⟩
  have one := all e
  have two := all f
  have same : value (environment (refDefaultModel526 e v t).assignment) .actual term =
      value (environment (refDefaultModel526 f v t).assignment) .actual term := rfl
  rw [same] at one
  have mixed : Equivalent (actualRefDefaultTy526 e v) (actualRefDefaultTy526 f v) :=
    ⟨subtype_trans one.2 two.1,subtype_trans two.2 one.1⟩
  exact different ((two_kind_ref_equivalent_iff442 ..).mp mixed).2.1

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
