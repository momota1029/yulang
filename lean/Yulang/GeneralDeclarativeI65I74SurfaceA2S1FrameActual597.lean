import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameData597
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Actual595

/-! Nonempty genuine source, independently emitted Rust receipts, and
their full application to the source-only syntax transfer theorem. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)
open File596
open SurfaceA2Goal594.Actual (seedImpl)

def twinReferenceFile : File :=
  fileOf (S1.Actual.duplicateParent.rows.map fun r => match r.value with
    | .impl d => .impl (if d == seedImpl then {d with body := "\t雪 ◎"} else d)
    | st => st)

def safeLeft : Frame := (actualTwinOwners[7]?).getD ⟨⟨0,0⟩,""⟩
def safeRight : Frame := (actualTwinOwners[8]?).getD ⟨⟨0,0⟩,""⟩
def swappedTwins : List Frame := (actualTwinOwners.set 7 safeRight).set 8 safeLeft

def genuineLeft : Mark :=
  ⟨7,.implDecl,⟨271,368⟩,.whereRhs,.typeExpression,.typeNamedArgument,⟨313,321⟩,⟨319,321⟩,"'r"⟩

def genuineRight : Mark :=
  ⟨8,.implDecl,⟨370,467⟩,.whereRhs,.typeExpression,.typeNamedArgument,⟨412,420⟩,⟨418,420⟩,"'r"⟩

set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

theorem genuine_transcript_syntax_scope : SyntaxScope twinReferenceFile := by
  apply (syntaxScope_fileOf_iff_grammar _).mpr
  decide

theorem genuine_fixture_original_text : actualTwinText = twinReferenceFile.text := by decide

theorem genuine_fixture_exact_root_tape :
    actualTwinOwners = rowFrames twinReferenceFile.rows := by decide

theorem genuine_fixture_exact_associated_tape :
    actualTwinChildren = expectedRawOrder twinReferenceFile := by decide

theorem genuine_fixture_supplies_every_s1_premise :
    AuthoredFile actualTwinText.toByteArray twinReferenceFile ∧
    actualTwinOwners = rowFrames twinReferenceFile.rows ∧
    actualTwinChildren = expectedRawOrder twinReferenceFile := by
  refine ⟨?_,genuine_fixture_exact_root_tape,genuine_fixture_exact_associated_tape⟩
  rw [genuine_fixture_original_text]
  exact authored_scope_has_exact_range genuine_transcript_syntax_scope

def genuineTransfer : LexicalTransfer := ⟨twinReferenceFile,actualTwinOwners,actualTwinChildren⟩

theorem genuine_fixture_applies_full_source_transfer :
    recoverLexicalTransfer actualTwinText.toByteArray = some genuineTransfer ∧
    verifyFramedCst actualTwinText.toByteArray actualTwinOwners actualTwinChildren = some twinReferenceFile :=
  ⟨recoverLexicalTransfer_iff_original_reference.mpr genuine_fixture_supplies_every_s1_premise,
   verifyFramedCst_iff_written_owners_and_children.mpr genuine_fixture_supplies_every_s1_premise⟩

theorem genuine_identical_decl_bodies_have_two_absolute_origins :
    actualTwinOwners.length = 13 ∧ actualTwinChildren.length = 17 ∧
    safeLeft.raw = safeRight.raw ∧
    safeLeft.span = ⟨271,368⟩ ∧ safeRight.span = ⟨370,467⟩ ∧
    (genuineLeft,⟨318,321⟩) ∈ actualTwinChildren ∧
    (genuineRight,⟨417,420⟩) ∈ actualTwinChildren := by decide

theorem genuine_rebased_raw_where_rhs_extracts_one_leading_space :
    safeLeft.raw.toByteArray.extract 47 50 = " 'r".toByteArray ∧
    safeRight.raw.toByteArray.extract 47 50 = " 'r".toByteArray := by decide

theorem swapping_identical_decl_receipts_rejects_actual_source :
    verifyOwnerFrames actualTwinText.toByteArray swappedTwins = none := by
  have authentic := original_frames_match_all_authored_owners genuine_fixture_supplies_every_s1_premise.1
  rw [←genuine_fixture_exact_root_tape] at authentic
  have twisted : actualTwinOwners ≠ swappedTwins := by decide
  unfold verifyOwnerFrames
  rw [authentic]
  change (if actualTwinOwners = swappedTwins then decodeOriginalAssociatedFile actualTwinText.toByteArray else none) = none
  simp [twisted]

theorem same_width_source_edit_cannot_reuse_old_owner_tape {a b : ByteArray} {tape : List Frame}
    (old : frameOriginal a = some tape) (distinct : b ≠ a) :
    verifyOwnerFrames b tape = none := by
  unfold verifyOwnerFrames
  cases newDoc : frameOriginal b with
  | none => simp
  | some xs =>
    have diff : xs ≠ tape := by
      intro eq
      subst xs
      exact distinct (same_original_owner_tape_forces_same_source_bytes newDoc old)
    simp [diff]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
