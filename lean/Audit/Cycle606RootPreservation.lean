import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootPreservation606
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead.PreservationExamples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5
open Inspect.Examples

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

theorem actual_keep_and_spare_source_picks_pass_the_scoped_root_gate :
    (∃ old, guardOriginalFirstProbe keepsRec.text.toByteArray 11 = some (.ordinaryProbe old) ∧
      runOriginal keepsRec.text.toByteArray 11 = some old) ∧
    (∃ old, guardOriginalFirstProbe S5.Examples.spareAbsent602.text.toByteArray 12 =
      some (.ordinaryProbe old) ∧ runOriginal S5.Examples.spareAbsent602.text.toByteArray 12 = some old) := by
  have keepSource := original_keep_and_label_supply_fixed_goal_premises.1
  have spareAuth := authored_scope_has_exact_range I116.Examples.spare_controls_well_scoped.1
  obtain ⟨keepPick,keepAt⟩ : ∃ pick, I116.sourceHeadPick keepsRec keepCall = some pick := by
    refine ⟨(I116.sourceHeadPick keepsRec keepCall).getD (actualPick keepsRec keepCall),?_⟩
    decide
  obtain ⟨sparePick,spareAt⟩ : ∃ pick, I116.sourceHeadPick S5.Examples.spareAbsent602 seedCall =
      some pick := by
    refine ⟨(I116.sourceHeadPick S5.Examples.spareAbsent602 seedCall).getD (actualPick positive seedCall),?_⟩
    decide
  exact ⟨independent_i116_source_pick_survives_the_scoped_root_gate keepSource.1 keepSource.2 keepAt,
    independent_i116_source_pick_survives_the_scoped_root_gate spareAuth
      (show CallAt S5.Examples.spareAbsent602 12 seedCall from rfl) spareAt⟩

#print axioms independent_i116_pick_supplies_its_direct_written_root_seat
#print axioms independent_i116_source_pick_survives_the_scoped_root_gate
#print axioms i116_reference_positive_is_not_rejected_at_the_scoped_root_gate
#print axioms actual_keep_and_spare_source_picks_pass_the_scoped_root_gate

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead.PreservationExamples
