import Yulang.GeneralDeclarativeI65I74G07ScopedRetainedEnvelope509
import Yulang.GeneralDeclarativeI65I74G07CatalogueFixture509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

private def emptyActualCatalogue509 {p : RetainedFull445.FullProblem} : ReadActualEvents509 p :=
  fun _ _ => none

set_option maxHeartbeats 8000000 in
theorem scoped_entry_keeps_raw_over_the_same_real_record_fixture509 :
    checkScopedEnvelope509 (Fixture508.ledger508 .exact true true) emptyActualCatalogue509
      (.inr .rawRoot) (.inr (.rawOrValue ⟨[],[],[]⟩)) = true ∧
    checkScopedEnvelope509 (Fixture508.ledger508 .exact true true) emptyActualCatalogue509
      (.inr (Fixture508.report508 .exact)) (.inr (.rawOrValue (Fixture508.valueWire508 77))) = false ∧
    checkScopedEnvelope509 (Fixture508.ledger508 .exact true true) emptyActualCatalogue509
      (.inr selectedReport509) (.inr (.selected cataloguedWire509)) = false ∧
    checkScopedEnvelope509 (Fixture508.ledger508 .exact false true) emptyActualCatalogue509
      (.inr (Fixture508.report508 .exact)) (.inr (.rawOrValue (Fixture508.valueWire508 77))) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem scoped_entry_uses_the_same_given_tree_and_where_after_write509 :
    checkScopedEnvelope509 twinLedger509 (readOriginalEventTable509 (originalEventPreorder509 twinTree509))
      (.inr selectedReport509) (.inr (.selected cataloguedWire509)) = true ∧
    checkScopedEnvelope509 twinLedger509 (readOriginalEventTable509 (originalEventPreorder509 twinTree509))
      (.inr selectedReport509) (.inr (.rawOrValue ⟨[],[],[]⟩)) = false ∧
    checkScopedEnvelope509 twinLedger509 emptyActualCatalogue509
      (.inr selectedReport509) (.inr (.selected cataloguedWire509)) = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
