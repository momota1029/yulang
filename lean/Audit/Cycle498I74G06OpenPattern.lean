import Yulang.GeneralDeclarativeI65I74G06OpenPattern498

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarationPatterns (Pattern normalize)

private def nestedOpen498 : Pattern :=
  .app 86 [.var 14,.variant 4 (.record 20 (.app 9 []) (.record 23 (.app 9 []) (.var 91)))]

private def hiddenOpen498 : Pattern :=
  .record 4 (.app 9 []) (.record 4 (.record 25 (.app 9 []) (.var 93)) (.app 1 []))

theorem genuine_finite_nested_where_open_binder_is_not_its_plain_sibling498 :
    checkNormalizedWhereOpenUse498 nestedOpen498 (.app 105 [.var 91]) 91 = true ∧
    checkNormalizedWhereOpenUse498 nestedOpen498 (.var 14) 14 = false ∧
    checkNormalizedWhereOpenUse498 nestedOpen498 (.var 14) 91 = false := by decide +kernel

theorem source_normalization_does_not_turn_hidden_payload_into_an_open_where_input498 :
    checkOpenBinder498 93 hiddenOpen498 = true ∧
    checkNormalizedWhereOpenUse498 hiddenOpen498 (.var 93) 93 = false := by decide +kernel

#print axioms check_open_binder_exact498
#print axioms check_open_args_exact498
#print axioms check_normalized_open_where_use_exact498
#print axioms genuine_finite_nested_where_open_binder_is_not_its_plain_sibling498
#print axioms source_normalization_does_not_turn_hidden_payload_into_an_open_where_input498
end Yulang.GeneralDeclarativeI65.I72.G06Scope498
