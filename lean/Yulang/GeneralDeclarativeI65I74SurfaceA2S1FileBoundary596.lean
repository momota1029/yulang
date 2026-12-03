import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileRoundtrip596
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileActual596
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileReceipt596

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)
open SurfaceA2Goal594.Actual (positive rows seedCall)

theorem decode_plain_body_iff_authored_file (bs : ByteArray) (f : File) :
    decodePlainAssociatedFile bs = some f ↔ AuthoredFile bs f ∧ implBodiesArePlain f = true := by
  rw [decode_plain_body_iff_canonical_and_no_percent, original_file_decoder_iff_actual_written_file]

theorem check_cst_iff_authored_file_and_actual_tape (bs : ByteArray)
    (tape : List (Mark × Span)) (f : File) :
    decodeAndCheckCst bs tape = some f ↔ AuthoredFile bs f ∧ tape = expectedRawOrder f := by
  rw [decode_check_cst_iff_canonical_and_exact_tape, original_file_decoder_iff_actual_written_file]

theorem authored_file_must_be_same_original_bytes {bs cs : ByteArray} {f : File}
    (b : AuthoredFile bs f) (c : AuthoredFile cs f) : bs = cs := b.1.trans c.1.symm

theorem no_different_bytes_can_return_the_same_authored_file {bs cs : ByteArray} {f : File}
    (b : decodeOriginalAssociatedFile bs = some f) (c : decodeOriginalAssociatedFile cs = some f) :
    bs = cs :=
  authored_file_must_be_same_original_bytes (authoredAssociatedDecoderSound b) (authoredAssociatedDecoderSound c)

theorem actual_long_operand_is_in_scope_of_bytes_decoder :
    decodeOriginalAssociatedFile sourceExtra.text.toByteArray = some sourceExtra ∧
    CallAt sourceExtra 11 longCall ∧
    decodePlainAssociatedFile sourceExtra.text.toByteArray = some sourceExtra := by
  obtain ⟨sc,call,plain⟩ := new_raw_fixture_is_a_real_canonical_input
  have file := authored_scope_has_exact_range sc
  exact ⟨(original_file_decoder_iff_actual_written_file _ _).mpr file,
    call,(decode_plain_body_iff_authored_file _ _).mpr ⟨file,plain⟩⟩

theorem exact_canonical_source_is_not_a_plain_body_certificate :
    decodeOriginalAssociatedFile interpolatedReference.text.toByteArray = some interpolatedReference ∧
    ¬ (decodePlainAssociatedFile interpolatedReference.text.toByteArray = some interpolatedReference) := by
  obtain ⟨scope,_,nonplain⟩ := prior_scope_counts_interpolation_as_one_written_body
  refine ⟨(original_file_decoder_iff_actual_written_file _ _).mpr
    (authored_scope_has_exact_range scope),?_⟩
  intro h
  have bad := ((decode_plain_body_iff_authored_file _ _).mp h).2
  rw [nonplain] at bad
  exact Bool.noConfusion bad

def changedCall : Call := {seedCall with binding := "resulT"}
def freshCallFile : File := fileOf (rows (.outVar "r") (.outVar "r") changedCall)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem same_width_fresh_call_is_original :
    SyntaxScope freshCallFile ∧
    freshCallFile.text.utf8ByteSize = positive.text.utf8ByteSize ∧
    freshCallFile.text ≠ positive.text ∧
    CallAt freshCallFile 11 changedCall ∧
    expectedRawOrder freshCallFile = expectedRawOrder positive := by
  refine ⟨?_,by decide,by decide,rfl,?_⟩
  · apply (syntaxScope_fileOf_iff_grammar _).mpr
    decide
  · rfl

/-- Child receipts alone do not attest unrelated call bytes. The source-only
decoder reruns on those bytes and recovers the modified call, never the old
file, even if its associated-type subtree receipts are reusable. -/
theorem same_child_tape_allows_fresh_original_but_not_old_file :
    decodeAndCheckCst freshCallFile.text.toByteArray (expectedRawOrder positive) = some freshCallFile ∧
    ¬ (decodeAndCheckCst freshCallFile.text.toByteArray (expectedRawOrder positive) = some positive) := by
  obtain ⟨sc,_,changed,_,tape⟩ := same_width_fresh_call_is_original
  have good := (check_cst_iff_authored_file_and_actual_tape _ _ _).mpr
    ⟨authored_scope_has_exact_range sc,tape.symm⟩
  refine ⟨good,?_⟩
  intro h
  have eq := Option.some.inj (good.symm.trans h)
  exact changed (congrArg File.text eq)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
