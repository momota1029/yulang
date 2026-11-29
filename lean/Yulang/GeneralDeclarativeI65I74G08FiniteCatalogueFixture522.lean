import Yulang.GeneralDeclarativeI65I74SourceSupply522
import Yulang.GeneralDeclarativeI65I74G08MixedFrozenPostfit521

set_option maxHeartbeats 58000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open SourceSupport502 (SourceSupply522 the_extended_original_supply_preserves_both_frozen_prior_layers522
  the_frozen_G07_is_closed_conditional_on_the_new_supply521)

theorem the_new_supply_layer_still_implies_the_original_conditional_g07_goal522
    (s : SourceSupply522) : ResidualScope508.G07Goal515 :=
  the_frozen_G07_is_closed_conditional_on_the_new_supply521
    (the_extended_original_supply_preserves_both_frozen_prior_layers522 s)

/-- The source bank is independent of the submitted body report.
Both stored packets are certified at their original input positions,
and both are actually needed in the unchanged finite replay. -/
theorem the_named_catalogue_coverage_is_nonempty_on_the_actual_mixed_where_and_b6_report522 :
    (∀ item ∈ mixedFrozenPackets521, G08CatalogueItem522 (frozenMixedLedger521 true) item) ∧
    runFrozenMixedReport521 true mixedFrozenPackets521 frozenMixedExpectedReport521 literalWhereCode518 = true ∧
    runFrozenMixedReport521 true (mixedFrozenPackets521.take 1) frozenMixedExpectedReport521 literalWhereCode518 = false ∧
    FitsFull frozenMixedAfter521.state (frozenMixedModel521 fixtureWholeTy517 (.base .bool)) := by
  refine ⟨?_,a_real_frozen_mixed_frame_emits_one_where_child_and_both_original_B6_rows521.1,
    a_real_frozen_mixed_frame_emits_one_where_child_and_both_original_B6_rows521.2.2.1,
    the_complete_mixed_tape_with_its_real_where_and_both_original_writes_has_a_shared_postfit521⟩
  intro item seen
  rw [mixedFrozenPackets521] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl|rfl <;> unfold G08CatalogueItem522 <;> decide +kernel

theorem missing_independent_lower_does_not_become_an_authorized_catalogue_item522 :
    ¬ G08CatalogueItem522 (frozenMixedLedger521 false) (.inl normalizedFixedPlainReport521,[30,31,32,0]) := by
  unfold G08CatalogueItem522
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
