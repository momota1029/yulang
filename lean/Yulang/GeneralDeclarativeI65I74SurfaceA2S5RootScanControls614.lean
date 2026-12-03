import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootScanBytes614
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoleControls613

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S5 Childless RoleScan613

set_option maxRecDepth 10000
set_option maxHeartbeats 9000000

theorem authored_scan_keeps_both_real_children_in_order_before_refusal :
    ((scanAuthored ambiguous).filter (fun a =>
      a.declaration.role == "Label" && a.declaration.head == .named "seed")).map
        (fun a => (a.ordinal,a.source)) = [(0,5),(1,6)] ∧
      I116.sourceHeadPick ambiguous seedCall = none := by
  decide

/-- A real earlier, nonmatching implementation must still consume
its ordinal before the later child and root. -/
def prefixedOriginal614 : File :=
  let base := rows (.outVar "r") (.outVar "r") seedCall
  fileOf (base.take 4 ++ [.role I116.Examples.spare,.impl {seedImpl with role := "Spare"}] ++ base.drop 4)

theorem a_nonmatching_implementation_still_advances_all_later_ordinals :
    ((scanAuthored prefixedOriginal614).map (fun a => (a.ordinal,a.source))) =
      [(0,5),(1,7),(2,8),(3,9),(4,11)] := by
  decide

theorem the_new_byte_gate_still_certifies_real_one_and_two_write_controls :
    (∃ r w, checkPhysicalRootScan Childless.Examples.actualDirect609.text.toByteArray 4 r w = true) ∧
    (∃ r w, checkPhysicalRootScan positive.text.toByteArray 11 r w = true) := by
  simpa only [cached_root_physical_gate_preserves_all_claims] using
    indexed_physical_gate_certifies_real_one_and_two_write_originals

theorem the_new_physical_and_legacy_gates_refuse_the_same_cross_occurrence_report
    {b : ByteArray} {q q' : Nat} {r : Report} {w w' : I116.FileWire}
    (different : q ≠ q') :
    (checkPhysicalRootScan b q r w = true → checkPhysicalRootScan b q' r w' = false) ∧
      (checkLegacyRootScan b q r w = true → checkLegacyRootScan b q' r w' = false) := by
  simpa only [cached_root_physical_gate_preserves_all_claims,cached_root_legacy_gate_preserves_all_claims] using
    (indexed_physical_and_legacy_gates_still_refuse_a_report_transplant
      (b := b) (r := r) (w := w) (w' := w') different)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
