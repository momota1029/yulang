import Yulang.GeneralDeclarativeI65I74G11EnrichAtlas525
import Yulang.GeneralDeclarativeI65I74ExplicitPickEntry419

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (liftProblem)
open ResidualScope508 (originalEventRows509 decodeRowWrite509
  physical_event_rows_reencode_the_same_demand_writes509)
open ExplicitPick419 (PickPacket one_output_is_zero419 actual_event_has_only_its_original_output419)

/-- Compatibility on the full old C419 slice, not merely its fixtures.
It does not invoke the old literal-row checker on new mixed outputs. -/
theorem every_original_C419_explicit_pick_compiles_to_its_exact_same_retained_write525
    {p : Checker408.Problem} (a : PickPacket p) :
    produceExplicitWritesFromSyntax525 a.declaration.frame
      (a.declaration.checked.2 _ (List.mem_of_getElem? a.declaration.authored)).identified =
      some [a.retained.write] := by
  let rows := originalEventRows509 (p := liftProblem p) a.event
  have actual : ExactExplicitRows525 (p := liftProblem p) a.event.frame rows := by
    refine ⟨a.event.outputs,fun i => ⟨a.declaration.explicit,?_⟩,rfl⟩
    rw [one_output_is_zero419 p a.single i]
    exact a.actualBody
  have h := previous_explicit_atlas_cannot_supply_a_different_encoding_or_change_any_target525 (p := liftProblem p) a.event.frame
    (a.declaration.checked.2 _ (List.mem_of_getElem? a.declaration.authored)).identified actual
  rw [show rows.map decodeRowWrite509 = Check408.encodedEventWrites a.event from
    physical_event_rows_reencode_the_same_demand_writes509 (p := liftProblem p) a.event,
    actual_event_has_only_its_original_output419 a] at h
  exact h

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
