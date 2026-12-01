import Yulang.GeneralDeclarativeI65I74G07MatchRetainedRows509
import Yulang.GeneralDeclarativeI65I74G07RetainedTwin509

set_option maxHeartbeats 8000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

theorem existing_target_receipt_distinguishes_the_exact_retained_twin509 :
    checkExistingTreeWrites509 selectedTree509 = false ∧
    checkExistingTreeWrites509 twinTree509 = true := by decide +kernel

theorem actual_b6_keep_rejects_same_rhs_at_a_different_original_address509 :
    let row := decodeRowWrite509 authoredFixedRow509
    checkExistingWrite509 twin509 {row with target := ⟨76,90⟩} = false ∧
    checkExistingWrite509 twin509 {row with occurrence := [61,5]} = false ∧
    checkExistingWrite509 twin509 {row with outputOrdinal := 1} = false ∧
    checkExistingWrite509 twin509 {row with declarationOrdinal := 1} = false ∧
    checkExistingWrite509 twin509 {row with typedRhs := .node 5 [20,1] []} = false := by decide +kernel

theorem executable_twin_retention_supports_the_old_dictionary_in_its_real_model509 :
    DictionaryEvidence problem509.old.state (model509 .int) root509 fullDict509 :=
  checked_existing_writes_supply_same_model_dictionary_for_the_given_tree509 twinTree509
    existing_target_receipt_distinguishes_the_exact_retained_twin509.2
    (model509 .int) the_int_twin_model_really_fits_after_materialization509

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
