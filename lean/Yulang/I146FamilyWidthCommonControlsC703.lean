import Yulang.I146FamilyWidthCommonCoverageC703

/-! Old independently proved family controls now use the same width /
head-tail readback. These are preservation checks of build paths, not
new source matchers. -/
namespace Yulang.I146.C703.FamilyReader

open Yulang.I143.C689
open Yulang.I144
open C690.Fragment (Program)
open Yulang.I146.C700.Profile (dataFirst)
open Yulang.I146.C700.Conformance (FamilyExact eight_examples_currently_through_common_check)

set_option maxHeartbeats 5000000 in
theorem old_captured_record_control_preserves_the_actual_readback :
    let i := C693.Structural.RecordGap.raw
    readback (s := 1) i.table i.ast = dataFirst (Program.family (s := 1) i) := rfl

set_option maxHeartbeats 5000000 in
theorem old_polymorphic_escape_preserves_the_actual_readback :
    let i := C692.PolyControls.escapingInput
    readback (s := 1) i.table i.ast = dataFirst (Program.family (s := 1) i) := rfl

theorem old_captured_record_is_exact_at_the_same_family_entry :
    Exact C693.Structural.RecordGap.raw := by
  obtain ⟨_,_,_,_,_,⟨r,ran,all⟩,_,_⟩ := eight_examples_currently_through_common_check
  exact ⟨r,old_captured_record_control_preserves_the_actual_readback.trans ran,all⟩

theorem old_poly_identity_escape_is_exact_at_the_same_family_entry :
    Exact C692.PolyControls.escapingInput := by
  obtain ⟨_,_,_,_,_,_,⟨r,ran,all⟩,_⟩ := eight_examples_currently_through_common_check
  exact ⟨r,old_polymorphic_escape_preserves_the_actual_readback.trans ran,all⟩

end Yulang.I146.C703.FamilyReader
