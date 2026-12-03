import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameActual597

/-! Preserve the boundary between physical framing, grammar and the
unformalized actual Rust parser. These claims are scoped to S1. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

open SurfaceA2Goal594
open File596

def unsupportedText : String := "word\n"
def unsupportedTape : List Frame := [⟨⟨0,4⟩,"word"⟩]

theorem framing_alone_admits_a_non_yulang_statement :
    frameOriginal unsupportedText.toByteArray = some unsupportedTape ∧
    verifyOwnerFrames unsupportedText.toByteArray unsupportedTape = none := by
  have frame : frameOriginal unsupportedText.toByteArray = some unsupportedTape := by
    unfold frameOriginal
    rw [string_from_its_own_bytes]
    rfl
  refine ⟨frame,?_⟩
  unfold verifyOwnerFrames
  rw [frame]
  change (if unsupportedTape = unsupportedTape then decodeOriginalAssociatedFile unsupportedText.toByteArray
    else none) = none
  simp only [ite_true]
  unfold decodeOriginalAssociatedFile
  rw [string_from_its_own_bytes]
  rfl

theorem empty_owner_tape_requires_one_original_lf {b : ByteArray} (h : frameOriginal b = some []) :
    b = "\n".toByteArray :=
  (frameOriginal_payload_reconstruction h).symm

theorem exactly_one_terminal_lf_can_frame_the_empty_file :
    frameOriginal "\n".toByteArray = some [] := by
  unfold frameOriginal
  rw [string_from_its_own_bytes]
  rfl

theorem original_invalid_utf8_can_supply_no_framing {b : ByteArray}
    (h : String.fromUTF8? b = none) : frameOriginal b = none := by
  simp [frameOriginal,h]

/-- Explicit stage boundary: a general production-parser refinement
would have to identify qualifying actual original CST observations
for every canonical file, not just the compared fixtures. This is not a
hypothesis of any proved S1 lemma or a theorem proved by fixture testing. -/
def GeneralProductionCstRefinement
    (read : ByteArray → Option (List Frame × List (Mark × SurfaceA1Goal570.Span))) : Prop :=
  ∀ b f, AuthoredFile b f → read b = some (rowFrames f.rows,expectedRawOrder f)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
