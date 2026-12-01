import Yulang.GeneralDeclarativeI65I74BinderEndpointAlgorithms505
import Yulang.GeneralDeclarativeI65I74OrdinaryGuardFixtures504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.BinderFixture505
open GeneralDeclarativeI65 (Binding)
open PresenceNormalForm (Atom)
open NativeCenter503 (realProblem503)

private def obligationsState505 : GeneralDeclarativeI65.State :=
  let former := realProblem503.old.state.core
  let atoms : List (Atom Nat) := [
    .tyLe (.var 3) (.var 11),.tyLe (.var 11) (.var 3),
    .tyLe (.var 4) (.var 12),.tyLe (.var 12) (.var 4),
    .rowLe (.var 7) (.var 21),.rowLe (.var 21) (.var 7),
    .rowLe (.var 8) (.var 22),.rowLe (.var 22) (.var 8)]
  let current := {former.current with ordinary := ⟨⟨atoms,[]⟩,[]⟩}
  {former with current := current}

private def v505 (n : Nat) : Binding := .value n (.var 3) (.var 4)
private def r505 (n : Nat) : Binding := .row n (.var 7) (.var 8)

/-- The actual atoms allow independent assignments to two different
binder names, but cannot be reused to supply a row and value for the
same binder. No join of independent witnesses is smuggled in. -/
theorem same_binder_cannot_switch_names_between_a_value_and_a_row_leaf505 :
    checkBinderEndpointCapture505 obligationsState505 [v505 701] = true ∧
    checkBinderEndpointCapture505 obligationsState505 [r505 701] = true ∧
    checkBinderEndpointCapture505 obligationsState505 [v505 701,r505 701] = false ∧
    checkBinderEndpointCapture505 obligationsState505 [v505 701,r505 702] = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem one_binder_can_choose_distinct_ends_but_not_swap_them505 :
    checkOneBinderEnd505 obligationsState505 [v505 701] false 701 11 = true ∧
    checkOneBinderEnd505 obligationsState505 [v505 701] true 701 12 = true ∧
    checkOneBinderEnd505 obligationsState505 [v505 701] false 701 12 = false ∧
    checkOneBinderEnd505 obligationsState505 [v505 701] true 701 11 = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem the_empty_binding_list_needs_no_source_row505 :
    checkBinderEndpointCapture505 obligationsState505 [] = true := rfl

#print axioms checkLeafCapture505_exact
#print axioms original_binding_depends_only_on_its_own_capture505
#print axioms source_binding_uses_only_its_lower_and_upper_names505
#print axioms checkOneBinderCapture505_exact
#print axioms check_binder_local_capture_is_exact_on_every_ordered_leaf_list505
#print axioms check_leaf_capture_splits_into_its_two_original_directions505
#print axioms a_binder_group_shares_a_single_key_at_each_end505
#print axioms search_lower_and_upper_keys_is_exact_for_the_same_binder505
#print axioms binder_endpoint_search_equals_the_paired_search505
#print axioms binder_endpoint_search_is_exact_for_every_ordered_leaf_list505
#print axioms same_binder_cannot_switch_names_between_a_value_and_a_row_leaf505
#print axioms one_binder_can_choose_distinct_ends_but_not_swap_them505
#print axioms the_empty_binding_list_needs_no_source_row505

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.BinderFixture505
