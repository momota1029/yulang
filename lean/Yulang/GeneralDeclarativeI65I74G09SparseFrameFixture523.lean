import Yulang.GeneralDeclarativeI65I74G09SparseFrameEntry523
import Yulang.GeneralDeclarativeI65I74G09OriginalFramesEmissionFixture523

set_option maxHeartbeats 57000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open ResidualScope508
open WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393 SourceHead AuthoredCandidate CandidateTape)
open GeneralDeclarativeWitnessDeclaredState357 (point)

def g09UnrelatedReadWithoutAtlas523 : I72.Request :=
  ⟨[990],g09SiblingWriter523.demand⟩

private def unneededOriginalWriterHead523 :
    SourceHead g09SiblingCore523 g09UnrelatedReadWithoutAtlas523 g09SiblingWriterDecl523 :=
  .ordered (fun _ => point 0) (.cons (.ordinary
    ⟨⟨.refl _, .refl _⟩,.variable 45,rfl,.direct (.structural (.capture (.refl _) (.refl _)))⟩) .nil)

private def unneededOriginalWriterFrame523 :
    AuthoredBodyFrame393 g09SiblingCore523 g09UnrelatedReadWithoutAtlas523 :=
  ⟨1,g09SiblingWriterDecl523,rfl,by decide +kernel,unusedPlacement403,fun _ => point 0⟩

private def unneededOriginalWriterCandidate523 :
    AuthoredCandidate g09SiblingCore523 g09UnrelatedReadWithoutAtlas523 g09SiblingWriterDecl523 :=
  ⟨by decide +kernel,
    (GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    (g09SiblingWriterSelected523 g09SiblingProblem523 rfl).node.checked.signature,
    unneededOriginalWriterHead523⟩

private def unneededOriginalWriterTape523 :
    CandidateTape g09SiblingCore523 g09UnrelatedReadWithoutAtlas523
      (GeneralDeclarativeI65.visible g09SiblingCore523 g09UnrelatedReadWithoutAtlas523) :=
  .next (.matched unneededOriginalWriterCandidate523) .nil

def unneededPhysicalWriterFrame523 (rows : List (RetainedEquation g09SiblingState523)) :
    PhysicalOriginalFrame509 (g09SiblingAt523 rows) :=
  let old := g09SiblingWriterSelected523 (g09SiblingAt523 rows) rfl
  ⟨g09UnrelatedReadWithoutAtlas523,⟨unneededOriginalWriterFrame523,unneededOriginalWriterTape523,
    ⟨old.safeRaw,rfl,rfl⟩,⟨unneededOriginalWriterCandidate523,0,1,.here _ _,rfl,rfl⟩,
    rfl,old.node.checked,fun _ _ => rfl⟩⟩

def g09SparseActualFrames523 (rows : List (RetainedEquation g09SiblingState523)) :
    List (PhysicalOriginalFrame509 (g09SiblingAt523 rows)) :=
  unneededPhysicalWriterFrame523 rows :: g09OriginalSiblingFrames523 rows

theorem the_unrelated_unread_frame_does_not_move_the_actual_owners_or_siblings_frame_index523 :
    (realizeG09PhysicalFrameTable523 (g09SparseActualFrames523 [])).isSome = false ∧
    (match produceG09SparseSiblingFramePass523 (g09SparseActualFrames523 []) g09SiblingOwner523 1 0 with
     | some (.cons (.node 2 .nil) .nil) => true
     | _ => false) = true ∧
    (produceG09SparseSiblingFramePass523 (g09SparseActualFrames523 []) g09SiblingOwner523 0 0).isSome = false ∧
    (produceG09SparseSiblingFramePass523 ((g09SparseActualFrames523 []).take 2) g09SiblingOwner523 1 0).isSome = false := by
  decide +kernel

def runG09SparseActualFrames523 (applied atEnd : Bool) : Option Bool := do
  let batch ← g09RowsFromOriginalSiblingFrames523
  let rows := if applied then (applyNovelG09Rows523 g09SiblingProblem523 batch).state.retained else []
  let p := g09SiblingAt523 rows
  let (coords,receipt) ← produceOpenSignedReceipt519 p g09SiblingChecked523
    g09ScalarPositions522 g09Rel522 g09Permit522
  pure (checkG09FromSparseSiblingFrames523 (g09SparseActualFrames523 rows)
    g09SiblingOwner523 1 0 atEnd (g09SiblingReadCandidates523 rows)
    g09SiblingChecked523 g09ScalarPositions522 g09Rel522 coords g09Permit522 receipt
    [57,58,59] X6Ambiguous417.report417)

theorem a_real_missing_unrelated_b6_does_not_prevent_the_final_exact_g09_result523 :
    runG09SparseActualFrames523 false true = some false ∧
    runG09SparseActualFrames523 true false = some false ∧
    runG09SparseActualFrames523 true true = some true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
