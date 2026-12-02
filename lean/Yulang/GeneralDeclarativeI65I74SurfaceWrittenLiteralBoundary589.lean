import Yulang.GeneralDeclarativeI65I74SurfaceWrittenReferenceActual589

/-! A pair certifies the literal bodies of elected declarations,
not the entire byte string as a cryptographic identity.  Both changed
files remain authentic inputs in the original scoped grammar. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open Runner588
open SurfaceA1Goal570.Positive

private def editedImpl (row : Located Statement) (rhs : String) : Located Statement :=
  match row.value with
  | .implementation d => {row with value := .implementation {d with rhs := {d.rhs with value := rhs}}}
  | _ => row

def unselectedLiteralEdit : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"rocks\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()\n",
    seedFile.statements.modify 4 (fun row => editedImpl row "rocks")⟩

def selectedLiteralEdit : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"αβ\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()\n",
    seedFile.statements.modify 3 (fun row => editedImpl row "αβ")⟩

def selectedLiteralImpl : Impl := {seedImpl0 with rhs := {seedImpl0.rhs with value := "αβ"}}

def selectedLiteralReport : SelectedReport :=
  {writtenSeedReport with child := some (0,⟨269,287⟩,⟨3,0,selectedLiteralImpl.rhs⟩)}

set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

theorem editing_an_unselected_literal_leaves_the_same_complete_reference :
    unselectedLiteralEdit.text ≠ seedFile.text ∧
    WrittenFileReference unselectedLiteralEdit 10 writtenSeedReport writtenSeedWire := by
  refine ⟨by decide,?_⟩
  let req : Located Clause := ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩
  have report : ExactSelectedReport unselectedLiteralEdit seedCall seedElection seedDictionary writtenSeedReport :=
    ⟨by decide,⟨6,seedImpl2,rfl,3,seedImpl0,rfl,rfl⟩,rfl,rfl,rfl,⟨seedImpl2,rfl,rfl,rfl⟩,
      ⟨seedImpl2,req,⟨3,0,seedImpl0.rhs⟩,rfl,rfl,rfl,seedImpl0,rfl,rfl,rfl⟩⟩
  have marks : ReadsMarks unselectedLiteralEdit seedCall seedElection writtenSeedWire := by
    refine ⟨5,"ShowPack",.inl 0,rfl,(by unfold SourceItem; decide),?_,?_⟩
    · intro m hm
      have e : m = (2,.matched) := by simpa [writtenSeedWire] using hm
      subst m
      exact ⟨some 0,by unfold ListCandidate; decide⟩
    · refine ⟨6,seedImpl2,req,rfl,rfl,?_⟩
      intro m hm
      have e : m = (0,.matched) ∨ m = (1,.mismatch) := by simpa [writtenSeedWire] using hm
      rcases e with e|e <;> subst m <;> simp only [LeafMarkMeaning,RigidCandidate] <;> decide
  exact ⟨by decide +kernel,seedCall,seedElection,5,"ShowPack",seedImpl2,rfl,rfl,rfl,report,marks,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,req,3,seedImpl0,rfl,rfl,rfl,rfl⟩

theorem editing_the_selected_child_literal_updates_the_exact_report_only :
    selectedLiteralEdit.text ≠ seedFile.text ∧
    WrittenFileReference selectedLiteralEdit 10 selectedLiteralReport writtenSeedWire := by
  refine ⟨by decide,?_⟩
  let req : Located Clause := ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩
  have report : ExactSelectedReport selectedLiteralEdit seedCall seedElection seedDictionary selectedLiteralReport :=
    ⟨by decide,⟨6,seedImpl2,rfl,3,selectedLiteralImpl,rfl,rfl⟩,rfl,rfl,rfl,⟨seedImpl2,rfl,rfl,rfl⟩,
      ⟨seedImpl2,req,⟨3,0,selectedLiteralImpl.rhs⟩,rfl,rfl,rfl,selectedLiteralImpl,rfl,rfl,rfl⟩⟩
  have marks : ReadsMarks selectedLiteralEdit seedCall seedElection writtenSeedWire := by
    refine ⟨5,"ShowPack",.inl 0,rfl,(by unfold SourceItem; decide),?_,?_⟩
    · intro m hm
      have e : m = (2,.matched) := by simpa [writtenSeedWire] using hm
      subst m
      exact ⟨some 0,by unfold ListCandidate; decide⟩
    · refine ⟨6,seedImpl2,req,rfl,rfl,?_⟩
      intro m hm
      have e : m = (0,.matched) ∨ m = (1,.mismatch) := by simpa [writtenSeedWire] using hm
      rcases e with e|e <;> subst m <;> simp only [LeafMarkMeaning,RigidCandidate] <;> decide
  exact ⟨by decide +kernel,seedCall,seedElection,5,"ShowPack",seedImpl2,rfl,rfl,rfl,report,marks,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,req,3,selectedLiteralImpl,rfl,rfl,rfl,rfl⟩

theorem actual_public_gate_distinguishes_selected_from_unselected_literal_edits :
    checkOriginalFile588 unselectedLiteralEdit 10 (.source writtenSeedReport) (.source writtenSeedWire) = true ∧
    checkOriginalFile588 selectedLiteralEdit 10 (.source selectedLiteralReport) (.source writtenSeedWire) = true ∧
    checkOriginalFile588 selectedLiteralEdit 10 (.source writtenSeedReport) (.source writtenSeedWire) = false := by
  have changed := editing_the_selected_child_literal_updates_the_exact_report_only.2
  refine ⟨(original_file_gate_iff_written_file_reference _ _ _ _).mpr
    editing_an_unselected_literal_leaves_the_same_complete_reference.2,
    (original_file_gate_iff_written_file_reference _ _ _ _).mpr changed,?_⟩
  cases ran : checkOriginalFile588 selectedLiteralEdit 10 (.source writtenSeedReport) (.source writtenSeedWire) with
  | false => rfl
  | true =>
    have same := any_two_authored_references_have_the_same_finite_pair
      ((original_file_acceptance_iff_authored_reference _ _ _ _).mp ran)
      ((original_file_acceptance_iff_authored_reference _ _ _ _).mp
        ((original_file_gate_iff_written_file_reference _ _ _ _).mpr changed))
    have diff := congrArg (fun r : SelectedReport => r.child.map (fun k => k.2.2.rhs.value)) same.1
    change some "seed" = some "αβ" at diff
    contradiction

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
