import Literal661
import ByteSpans661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

private def headText : String := "my answer = "
private def recvText : String := "({slot: wind released})"
private def fieldText : String := ".render"
private def argText : String := "(cobalt::blue)"
private theorem actual_aligned :
    I137Terminal661.auditedCallLine661 = headText ++ recvText ++ fieldText ++ " " ++ argText := by
  rfl

/-- Three exact physical windows in the original independent fixture.
Equality is to the input source bytes at their original ordinal and
coordinates, not to an emitted spelling of a lowered expression. -/
theorem audit_three_original_windows661 :
    WindowInOriginal I136.auditFiles651 recvText.toUTF8 ⟨"entry.yu",21,1157,1180⟩ ∧
    WindowInOriginal I136.auditFiles651 fieldText.toUTF8 ⟨"entry.yu",21,1180,1187⟩ ∧
    WindowInOriginal I136.auditFiles651 argText.toUTF8 ⟨"entry.yu",21,1188,1202⟩ := by
  have r := middle_has_original_bytes _ _ _ _ headText recvText
      (fieldText ++ " " ++ argText) exact_original_slices661
      (by simpa [String.append_assoc] using actual_aligned) (by decide)
  have f := middle_has_original_bytes _ _ _ _ (headText ++ recvText) fieldText
      (" " ++ argText) exact_original_slices661
      (by simpa [String.append_assoc] using actual_aligned) (by decide)
  have a := middle_has_original_bytes _ _ _ _ (headText ++ recvText ++ fieldText ++ " ") argText
      "" exact_original_slices661 (by simpa using actual_aligned) (by decide)
  rw [I136.audit_terminal_exact651] at r f a
  exact ⟨r,f,a⟩

#print axioms audit_three_original_windows661

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
