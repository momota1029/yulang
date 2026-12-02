import Yulang.GeneralDeclarativeI65I74SurfaceSelectedTapeActual591

/-! A real canonical source edit with unchanged scalar count but wider
UTF-8 changes the following absolute byte coordinates. The finite choice
and raw-equation wire is unchanged; the old located report is rejected. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open Positive S1 S1.Positive573 S1.S2 S1.S2.S3 S1.S2.S3.Acceptance589 S1.S2.S3.Runner588

def utfImpl : Impl := {seedImpl2 with rhs := ⟨⟨313,327⟩,"束ねる⛄"⟩}

def utfReport : SelectedReport :=
  {writtenSeedReport with callSite := utfCall.site, rootBody := ⟨6,2,utfImpl.rhs⟩}

set_option maxRecDepth 22000 in
set_option maxHeartbeats 19000000 in
theorem wide_utf8_original_has_the_full_written_reference :
    WrittenFileReference utfFile 10 utfReport writtenSeedWire := by
  let req : Located Clause := ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩
  have sel : Selects utfFile utfCall seedElection := by decide
  have report : ExactSelectedReport utfFile utfCall seedElection seedDictionary utfReport :=
    ⟨sel,⟨6,utfImpl,rfl,3,seedImpl0,rfl,rfl⟩,rfl,rfl,rfl,⟨utfImpl,rfl,rfl,rfl⟩,
      ⟨utfImpl,req,⟨3,0,seedImpl0.rhs⟩,rfl,rfl,rfl,seedImpl0,rfl,rfl,rfl⟩⟩
  have marks : ReadsMarks utfFile utfCall seedElection writtenSeedWire := by
    refine ⟨5,"ShowPack",.inl 0,rfl,by unfold SourceItem; decide,?_,?_⟩
    · intro m hm
      have e : m = (2,.matched) := by simpa [writtenSeedWire] using hm
      subst m
      exact ⟨some 0,by unfold ListCandidate; decide⟩
    · refine ⟨6,utfImpl,req,rfl,rfl,?_⟩
      intro m hm
      have e : m = (0,.matched) ∨ m = (1,.mismatch) := by simpa [writtenSeedWire] using hm
      rcases e with e|e <;> subst m <;> simp only [LeafMarkMeaning,RigidCandidate] <;> decide
  exact ⟨utf8_input_has_real_call_and_multibyte_rhs.1,utfCall,seedElection,5,"ShowPack",
    utfImpl,rfl,rfl,rfl,report,marks,rfl,rfl,rfl,rfl,rfl,rfl,rfl,req,3,seedImpl0,rfl,rfl,rfl,rfl⟩

theorem wide_utf8_changes_source_spans_but_keeps_the_exact_choice_wire :
    String.length "束ねる⛄" = String.length "pack" ∧
    ((quoted "束ねる⛄").utf8ByteSize = (quoted "pack").utf8ByteSize + 8) ∧
    utfReport.callSite.startByte = writtenSeedReport.callSite.startByte + 8 ∧
    checkOriginalFile588 utfFile 10 (.source utfReport) (.source writtenSeedWire) = true ∧
    checkOriginalFile588 utfFile 10 (.source writtenSeedReport) (.source writtenSeedWire) = false := by
  refine ⟨by decide,by decide,rfl,
    (original_file_gate_iff_written_file_reference ..).mpr wide_utf8_original_has_the_full_written_reference,?_⟩
  cases ran : checkOriginalFile588 utfFile 10 (.source writtenSeedReport) (.source writtenSeedWire) with
  | false => rfl
  | true =>
    obtain ⟨row,call,_,_,atRow,asCall,site,_⟩ := original_file_acceptance_implies_authored_byte_receipt ran
    have loc : CallAt utfFile 10 utfCall := utf8_input_has_real_call_and_multibyte_rhs.2.1
    have actual : CallAt utfFile 10 call := by
      unfold CallAt atStmt
      rw [atRow,Option.map_some,asCall]
    have id : call = utfCall :=
      Statement.invocation.inj (Option.some.inj (actual.symm.trans loc))
    subst call
    have impossible := congrArg Span.startByte site
    change (456 : Nat) = 464 at impossible
    exact False.elim ((by decide : (456 : Nat) ≠ 464) impossible)

theorem wide_utf8_report_is_read_from_the_actual_emitted_tape :
    ∃ c t p s, Emit574.emit utfFile 10 = some t ∧ ExactTape utfFile 10 c t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      StageByteCoverage utfFile 10 c p s ∧ ReportTapeReads t 10 utfReport ∧
      SelectedWhereAlignment utfFile s utfReport :=
  positive_file_gate_has_one_shared_tape_and_stage_with_exact_authored_reads
    (f := utfFile) (q := 10) (r := utfReport) (w := writtenSeedWire)
    wide_utf8_changes_source_spans_but_keeps_the_exact_choice_wire.2.2.2.1

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
