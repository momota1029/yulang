import Yulang.GeneralDeclarativeI65I74SurfaceAuthoredByteControls591
import Yulang.GeneralDeclarativeI65I74SurfaceS1Positive573

/-! The byte witness is about written text, including the interpolation
spelling already inside the frozen source domain. This does not check or
evaluate the corresponding Rust/Yulang interpolation expression. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open Positive S1.Positive573 S1.S2.S3 S1.S2.S3.Acceptance589 S1.S2.S3.Runner588

def interpolatedReport : SelectedReport :=
  {writtenSeedReport with rootBody := ⟨6,2,interpolatedImpl.rhs⟩}

set_option maxRecDepth 22000 in
set_option maxHeartbeats 17000000 in
theorem interpolated_spelling_still_has_the_full_syntactic_report :
    WrittenFileReference interpolatedFile 10 interpolatedReport writtenSeedWire := by
  let req : Located Clause := ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩
  have select : Selects interpolatedFile seedCall seedElection := by decide
  have report : ExactSelectedReport interpolatedFile seedCall seedElection seedDictionary interpolatedReport :=
    ⟨select,⟨6,interpolatedImpl,rfl,3,seedImpl0,rfl,rfl⟩,rfl,rfl,rfl,
      ⟨interpolatedImpl,rfl,rfl,rfl⟩,
      ⟨interpolatedImpl,req,⟨3,0,seedImpl0.rhs⟩,rfl,rfl,rfl,seedImpl0,rfl,rfl,rfl⟩⟩
  have marks : ReadsMarks interpolatedFile seedCall seedElection writtenSeedWire := by
    refine ⟨5,"ShowPack",.inl 0,rfl,by unfold SourceItem; decide,?_,?_⟩
    · intro m hm
      have e : m = (2,.matched) := by simpa [writtenSeedWire] using hm
      subst m
      exact ⟨some 0,by unfold ListCandidate; decide⟩
    · refine ⟨6,interpolatedImpl,req,rfl,rfl,?_⟩
      intro m hm
      have e : m = (0,.matched) ∨ m = (1,.mismatch) := by simpa [writtenSeedWire] using hm
      rcases e with e|e <;> subst m <;> simp only [LeafMarkMeaning,RigidCandidate] <;> decide
  exact ⟨interpolation_bytes_are_in_the_same_fixed_domain.1,seedCall,seedElection,5,"ShowPack",
    interpolatedImpl,rfl,rfl,rfl,report,marks,rfl,rfl,rfl,rfl,rfl,rfl,rfl,req,3,seedImpl0,rfl,rfl,rfl,rfl⟩

theorem positive_byte_receipt_can_name_interpolation_spelling_without_evaluating_it :
    checkOriginalFile588 interpolatedFile 10 (.source interpolatedReport) (.source writtenSeedWire) = true ∧
    ByteReceipt interpolatedFile 10 interpolatedReport ∧
    BytesAt interpolatedFile ⟨313,319⟩ (quoted "%{u}") ∧
    ¬ BytesAt interpolatedFile ⟨313,319⟩ (quoted "pack") := by
  have r := interpolated_spelling_still_has_the_full_syntactic_report
  have ok := (original_file_gate_iff_written_file_reference ..).mpr r
  have bytes := written_reference_exposes_exact_byte_receipt r
  obtain ⟨_,_,_,_,_,_,_,_,_,body,_⟩ := bytes
  have text : BytesAt interpolatedFile ⟨313,319⟩ (quoted "%{u}") := body.2.2.2.2
  exact ⟨ok,written_reference_exposes_exact_byte_receipt r,text,fun wrong =>
    (by decide : quoted "%{u}" ≠ quoted "pack") (token_at_one_original_span_is_unique text wrong)⟩

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
