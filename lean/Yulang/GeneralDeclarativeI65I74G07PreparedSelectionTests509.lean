import Yulang.GeneralDeclarativeI65I74G07CheckPreparedSelected509
import Yulang.GeneralDeclarativeI65I74G07ExactStoredTests509

set_option maxHeartbeats 8000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

def preparedWire509 : PreparedSelectedWire509 := ⟨⟨path509,path509⟩,namedEvidence509⟩

theorem same_original_selected_report_waits_for_its_exact_retained_row509 :
    checkPreparedSelected509 ledger509 site509 selectedTree509 rfl site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 preparedWire509 = false ∧
    checkPreparedSelected509 twinLedger509 twinSite509 twinTree509 rfl site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 preparedWire509 = true := by
  decide +kernel

theorem retained_selected_guard_keeps_the_actual_where_and_ordered_write_data509 :
    checkPreparedSelected509 twinLedger509 twinSite509 twinTree509 rfl site509.key originalEndpoint509
      originalEndpoint509 {actualUse509.key with child := [61,4,1]} selectedResult509 preparedWire509 = false ∧
    checkPreparedSelected509 twinLedger509 twinSite509 twinTree509 rfl site509.key originalEndpoint509
      originalEndpoint509 actualUse509.key {selectedResult509 with writes := []} preparedWire509 = false ∧
    checkPreparedSelected509 twinLedger509 twinSite509 twinTree509 rfl site509.key originalEndpoint509
      originalEndpoint509 actualUse509.key {selectedResult509 with writes := selectedResult509.writes ++ selectedResult509.writes}
      preparedWire509 = false ∧
    checkPreparedSelected509 twinLedger509 twinSite509 twinTree509 rfl site509.key originalEndpoint509
      originalEndpoint509 actualUse509.key {selectedResult509 with verdict := .pending}
      preparedWire509 = false := by decide +kernel

theorem published_prepared_guard_is_nonempty_and_sound_in_the_actual_twin509 :
    ∃ m, FitsFull twin509.state m ∧
      ExactResidualEvidence508 twin509 twinLedger509 m selectedReport509 := by
  refine ⟨model509 .int,the_int_twin_model_really_fits_after_materialization509,?_⟩
  exact prepared_selected_checker_has_original_meaning_in_every_fit_of_the_same_state509
    twinLedger509 twinSite509 twinTree509 rfl _ _ _ _ _ preparedWire509
    same_original_selected_report_waits_for_its_exact_retained_row509.2
    (model509 .int) the_int_twin_model_really_fits_after_materialization509

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
