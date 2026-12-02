import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRoster587
import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRosterPremise586

/-! The actual seed and duplicate supply every caller premise and run
the SAME executable roster. The duplicate is not a diagnosis. -/
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586

open SurfaceA1Goal570.Positive

theorem actual_seed_uses_the_completed_frozen_enum_roster :
    ∃ (route : Tape → Option EnumRouting) (out : EnumRouting) (x : EnumRootRow) (b : ChildRows),
      route (Emit574.emittedTape seedFile 10) = some out ∧ out.elected = some seedElection ∧
      x ∈ out.rows ∧ x.ordinal = 2 ∧ x.source = 6 ∧ x.child = some b ∧
      b.original.parent.clauseSpan.startByte = 269 ∧
      b.rows = [⟨0,3,.matched⟩,⟨1,4,.mismatch⟩] :=
  genuine_seed_positive_applies_the_whole_new_frozen_enum_goal unchanged_surface_enum_root_roster_goal_holds

theorem actual_duplicate_uses_the_completed_frozen_enum_roster :
    ∃ (route : Tape → Option EnumRouting) (out : EnumRouting) (x : EnumRootRow) (b : ChildRows),
      route (Emit574.emittedTape Boundary577.duplicateFile 11) = some out ∧ out.elected = none ∧
      x ∈ out.rows ∧ x.ordinal = 2 ∧ x.source = 6 ∧ x.child = some b ∧
      b.rows = [⟨0,3,.matched⟩,⟨1,4,.mismatch⟩,⟨4,9,.matched⟩] :=
  actual_duplicate_child_applies_the_frozen_goal_but_does_not_select unchanged_surface_enum_root_roster_goal_holds

def enumRosterView587 (x : EnumRouting) :=
  (x.item.rawOrdinal,x.item.slot,x.elected,x.rows.map fun row =>
    (row.ordinal,row.source,row.offer,row.child.map fun b =>
      (b.original.parent.clauseSpan.startByte,b.rows)))

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
