import Yulang.GeneralDeclarativeI65I74OriginalG07G08SupplyProof564
import Yulang.GeneralDeclarativeI65I74G07ActualExpandedSupply521
import Yulang.GeneralDeclarativeI65I74G08FiniteCatalogueFixture522
import Yulang.GeneralDeclarativeI65I74GuardedSupplyWitness507

set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
open SourceSupport502

/-- The shared proof-level source covers the actual old report and its
original literal writes, without prescribing a choice of hidden proof. -/
theorem the_actual_original_root_report_has_a_shared_source_and_the_same_literal_writes564 :
    ∃ (source : SeparateChosenInputs517 problem509)
      (a : OriginalSelectedWriteAnchor515 ledger509 site509.key originalEndpoint509
        originalEndpoint509 actualUse509.key selectedResult509),
      (∀ row ∈ originalEventPreorder509 a.tree, ReadsChosenPhysicalSlot517 source row) ∧
      a.rows.map decodeRowWrite509 = selectedResult509.writes := by
  obtain ⟨source,contains⟩ := original_split_source_producer_holds564
    fixed_guarded_source_supply_holds_on_independent_original_stages507 problem509 ledger509
  obtain ⟨a,h⟩ := contains _ _ _ _ _ the_frozen_selected_report_has_a_real_original_tree_and_write509
  exact ⟨source,a,h,(anchor_uses_the_actual_literal_rows_in_the_original_order515 a).1⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

/-- Only a fixture spelling for the two known wire positions, not a new
election rule. The searched catalogue itself does not have the report. -/
def pickMixedCatalogueWires564 (known : Bool) : List FrozenGroupWire521 :=
  let cat := sharedFrozenCatalogue564 (frozenMixedLedger521 known)
  let a := cat.find? fun
    | (.inl r,w) => r.visible == 0 && r.localReport.argument == 0 &&
        r.localReport.tag == 17 && w == [30,31,32,0]
    | _ => false
  let b := cat.find? fun
    | (.inr r,w) => r.visible == 0 && r.argument == 1 &&
        r.tag == 13 && r.name == 20 && w == [31,32,61,70,62]
    | _ => false
  [a,b].filterMap id

theorem the_generated_shared_catalogue_replays_the_actual_mixed_where_and_both_writes564 :
    (pickMixedCatalogueWires564 true).length = 2 ∧
    runFrozenMixedReport521 true (pickMixedCatalogueWires564 true)
      frozenMixedExpectedReport521 literalWhereCode518 = true ∧
    runFrozenMixedReport521 true (pickMixedCatalogueWires564 true)
      frozenMixedExpectedReport521 .nil = false ∧
    runFrozenMixedReport521 true (pickMixedCatalogueWires564 true)
      {frozenMixedExpectedReport521 with writes := frozenMixedExpectedReport521.writes.reverse}
      literalWhereCode518 = false := by
  decide +kernel

theorem the_same_catalogue_generator_cannot_recover_the_missing_independent_plain_lower564 :
    (pickMixedCatalogueWires564 false).length = 1 ∧
    runFrozenMixedReport521 false (pickMixedCatalogueWires564 false)
      frozenMixedExpectedReport521 literalWhereCode518 = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
