import Yulang.GeneralDeclarativeI65I74SurfaceWrittenFileReference589
import Yulang.GeneralDeclarativeI65I74SurfaceA1Positive570

/-! Hand-read finite references for the two real written files. They
are produced independently, not obtained by inverting a passing gate. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open Runner588
open SurfaceA1Goal570.Positive

def writtenSeedReport : SelectedReport :=
  ⟨⟨456,480⟩,seedDictionary,⟨6,2,⟨⟨313,319⟩,"pack"⟩⟩,
    some (0,⟨269,287⟩,⟨3,0,⟨⟨130,136⟩,"seed"⟩⟩),[]⟩

def writtenSeedWire : SurfaceWire :=
  ⟨2,some 0,0,[0,1,2],[(2,.matched)],[(0,.matched),(1,.mismatch)],[]⟩

def writtenKeepReport : SelectedReport :=
  ⟨⟨456,472⟩,captureDictionary,⟨8,3,⟨⟨402,408⟩,"kept"⟩⟩,none,[]⟩

def writtenKeepWire : SurfaceWire :=
  ⟨3,none,0,[0,1],[(3,.matched)],[],[]⟩

theorem written_seed_fulfils_the_entire_independent_reference :
    WrittenFileReference seedFile 10 writtenSeedReport writtenSeedWire := by
  let req : Located Clause := ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩
  have report : ExactSelectedReport seedFile seedCall seedElection seedDictionary writtenSeedReport :=
    ⟨seed_independent_selection,⟨6,seedImpl2,rfl,3,seedImpl0,rfl,rfl⟩,rfl,rfl,rfl,
      ⟨seedImpl2,rfl,rfl,rfl⟩,
      ⟨seedImpl2,req,⟨3,0,seedImpl0.rhs⟩,rfl,rfl,rfl,seedImpl0,rfl,rfl,rfl⟩⟩
  have marks : ReadsMarks seedFile seedCall seedElection writtenSeedWire := by
    refine ⟨5,"ShowPack",.inl 0,rfl,by unfold SourceItem; decide,?_,?_⟩
    · intro m hm
      have e : m = (2,.matched) := by simpa [writtenSeedWire] using hm
      subst m
      exact ⟨some 0,by unfold ListCandidate; decide⟩
    · refine ⟨6,seedImpl2,req,rfl,rfl,?_⟩
      intro m hm
      have e : m = (0,.matched) ∨ m = (1,.mismatch) := by
        simpa [writtenSeedWire] using hm
      rcases e with e|e <;> subst m <;> simp only [LeafMarkMeaning,RigidCandidate] <;> decide
  exact ⟨seed_scope,seedCall,seedElection,5,"ShowPack",seedImpl2,seed_call,rfl,rfl,report,marks,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,req,3,seedImpl0,rfl,rfl,rfl,rfl⟩

theorem written_keep_fulfils_the_entire_independent_reference :
    WrittenFileReference captureFile 10 writtenKeepReport writtenKeepWire := by
  have report : ExactSelectedReport captureFile captureCall captureElection captureDictionary writtenKeepReport :=
    ⟨capture_independent_selection,⟨8,captureImpl3,rfl,rfl⟩,rfl,rfl,rfl,
      ⟨captureImpl3,rfl,rfl,rfl⟩,rfl⟩
  have marks : ReadsMarks captureFile captureCall captureElection writtenKeepWire := by
    refine ⟨7,"Keep",.inr 9,rfl,by unfold SourceItem; decide,?_,rfl⟩
    intro m hm
    have e : m = (3,.matched) := by simpa [writtenKeepWire] using hm
    subst m
    exact ⟨none,by unfold ListCandidate; decide⟩
  exact ⟨capture_scope,captureCall,captureElection,7,"Keep",captureImpl3,capture_call,rfl,rfl,report,marks,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_seed_with_hand_read_reference_is_accepted :
    checkOriginalFile588 seedFile 10 (.source writtenSeedReport) (.source writtenSeedWire) = true :=
  (original_file_gate_iff_written_file_reference _ _ _ _).mpr written_seed_fulfils_the_entire_independent_reference

theorem actual_keep_with_hand_read_reference_is_accepted :
    checkOriginalFile588 captureFile 10 (.source writtenKeepReport) (.source writtenKeepWire) = true :=
  (original_file_gate_iff_written_file_reference _ _ _ _).mpr written_keep_fulfils_the_entire_independent_reference

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
