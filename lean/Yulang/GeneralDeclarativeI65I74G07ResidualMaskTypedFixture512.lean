import Yulang.GeneralDeclarativeI65I74G07ResidualMaskModel512

set_option maxHeartbeats 10000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open CommonRoleCanonicalRows (Row capture)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeRecordSpine330 (Terminal)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)

local instance : DecidableEq Expr := fun a b => decidable_of_iff (eqExpr a b = true) (eq_expr a b)

def checkNestedTypedRemainder512 (endpoint : EndpointShape508) (first last : List Nat)
    (fields : Row Expr) (tag : EndView508) : Bool :=
  decide ((endpoint.remainder first).map (fun prior => (capture last prior.1,prior.2)) =
    some (fields,tag))

theorem nested_typed_remainder_check_has_exactly_original_survivors_and_endpoint_tag512
    (endpoint : EndpointShape508) (first last : List Nat) (fields : Row Expr) (tag : EndView508) :
    checkNestedTypedRemainder512 endpoint first last fields tag = true ↔
      Terminal endpoint.ending ∧ fields = capture (first ++ last) endpoint.rows ∧
        tag = authoredEnd508 endpoint.ending := by
  unfold checkNestedTypedRemainder512
  rw [decide_eq_true_eq,the_second_mask_preserves_the_exact_typed_terminal_and_original_survivors512]
  constructor
  · exact printed_remainder_keeps_exact_authored_terminal_and_survivors508 endpoint (first++last) fields tag
  · rintro ⟨closed,rfl,rfl⟩
    rcases endpoint with ⟨source,ending,fields⟩
    cases closed <;> rfl

namespace TypedMaskFixture512

def originalRows512 : Row Expr :=
  [(20,.variable 800),(21,.variable 801),(22,.variable 802),
   (20,.variable 900),(21,.variable 901)]

def exactEndpoint512 : EndpointShape508 := ⟨originalRows512,.primitive .exactEmpty [],[]⟩
def widthEndpoint512 : EndpointShape508 := ⟨originalRows512,.primitive .emptyRecord [],[]⟩
def openEndpoint512 : EndpointShape508 := ⟨originalRows512,.variable 999,[]⟩

theorem three_authored_labels_two_masks_keep_the_first_unmasked_value_in_both_closed_views512 :
    checkNestedTypedRemainder512 exactEndpoint512 [20] [22] [(21,.variable 801)] .exact = true ∧
      checkNestedTypedRemainder512 widthEndpoint512 [20] [22] [(21,.variable 801)] .width = true :=
  by decide +kernel

theorem a_shadowed_payload_or_removed_field_cannot_be_resurrected_by_the_second_mask512 :
    checkNestedTypedRemainder512 exactEndpoint512 [20] [22] [(21,.variable 901)] .exact = false ∧
      checkNestedTypedRemainder512 exactEndpoint512 [20] [22]
        [(20,.variable 900),(21,.variable 801)] .exact = false := by decide +kernel

theorem no_closed_tag_can_replace_the_actual_open_or_different_closed_endpoint512 :
    checkNestedTypedRemainder512 openEndpoint512 [20] [22] [(21,.variable 801)] .exact = false ∧
      checkNestedTypedRemainder512 widthEndpoint512 [20] [22] [(21,.variable 801)] .exact = false ∧
      checkNestedTypedRemainder512 exactEndpoint512 [20] [22] [(21,.variable 801)] .width = false :=
  by decide +kernel

end TypedMaskFixture512
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
