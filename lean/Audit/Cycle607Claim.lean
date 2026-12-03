import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputReference607
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput.ClaimExamples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596
open SurfaceA1Goal570 (key)

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

def originalPick607 (f : File) : Pick :=
  let unavailable : Entry := ⟨0,0,⟨0,0⟩,seedImpl⟩
  ⟨(I116.authoredEntryAt f 7).getD unavailable,
    some ((I116.authoredEntryAt f 5).getD unavailable)⟩

theorem actual_matching_and_mismatching_have_the_same_precomparison_child :
    ∃ x y u v, checkOutputClaim checkRose.text.toByteArray 11 (x,u) = true ∧
      checkOutputClaim wrongAzure.text.toByteArray 11 (y,v) = true ∧
      x.input.child.attempt.implOwner = y.input.child.attempt.implOwner ∧
      x.input.child.attempt.implOrdinal = y.input.child.attempt.implOrdinal := by
  let left := originalPick607 checkRose
  let right := originalPick607 wrongAzure
  have la := authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.1
  have ra := authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.2
  have lc : CallAt checkRose 11 seedCall := rfl
  have rc : CallAt wrongAzure 11 seedCall := rfl
  have lp : I116.sourceHeadPick checkRose seedCall = some left := by decide
  have rp : I116.sourceHeadPick wrongAzure seedCall = some right := by decide
  let lroot := left.root
  let rroot := right.root
  let lleaf := (I116.authoredEntryAt checkRose 5).getD ⟨0,0,⟨0,0⟩,seedImpl⟩
  let rleaf := (I116.authoredEntryAt wrongAzure 5).getD ⟨0,0,⟨0,0⟩,seedImpl⟩
  change I116.sourceHeadPick checkRose seedCall = some ⟨lroot,some lleaf⟩ at lp
  change I116.sourceHeadPick wrongAzure seedCall = some ⟨rroot,some rleaf⟩ at rp
  obtain ⟨_,_,x,u,_,_,hitL,_,_⟩ :=
    independent_ground_child_pick_reaches_original_fitted_post_write la lc lp
  obtain ⟨_,_,y,v,_,_,hitR,_,_⟩ :=
    independent_ground_child_pick_reaches_original_fitted_post_write ra rc rp
  have cL := output_claim_checker_recomputes_the_exact_file_result.mpr hitL
  have cR := output_claim_checker_recomputes_the_exact_file_result.mpr hitR
  obtain ⟨xSrc,xOrd⟩ := verified_post_write_uses_the_independent_original_child_ordinal la lc lp cL
  obtain ⟨ySrc,yOrd⟩ := verified_post_write_uses_the_independent_original_child_ordinal ra rc rp cR
  exact ⟨x,y,u,v,cL,cR,xSrc.trans (by exact ySrc.symm),xOrd.trans (by exact yOrd.symm)⟩

def twoGroundCalls607 : File :=
  fileOf (rows (.named "rose") (.named "rose") seedCall ++
    [.call {seedCall with binding := "later"}])

def claimControls : IO Unit := do
  let b := twoGroundCalls607.text.toByteArray
  let some first@(x,.closed _ _ true) := readAfterWrite b 11
    | throw (IO.userError "first original did not yield its actual post-write claim")
  let some later@(y,.closed _ _ true) := readAfterWrite b 12
    | throw (IO.userError "second original did not yield its actual post-write claim")
  if !checkOutputClaim b 11 first || !checkOutputClaim b 12 later ||
      checkOutputClaim b 12 first || checkOutputClaim b 11 later ||
      x.outputSlot != y.outputSlot || x.tokenStart != y.tokenStart ||
      x.writerOwner != y.writerOwner || x.callOwner != 11 || y.callOwner != 12 then
    throw (IO.userError "the same source child was not isolated at its actual original call")
  let changes : List PostedLiteral := [
    {x with rawAddress := x.rawAddress - 1},
    {x with outputSlot := x.input.whereSite.id},
    {x with tokenStart := x.tokenStart+1},
    {x with writerOwner := x.writerOwner+1},
    {x with writerOrdinal := x.writerOrdinal+1},
    {x with callOwner := x.callOwner+1},
    {x with postCtor := x.postCtor+1}]
  for altered in changes do
    if checkOutputClaim b 11 (altered,first.2) then
      throw (IO.userError "changed evidence forged an original accepted claim")
  let bad := wrongAzure.text.toByteArray
  let some badClaim@(actual,.closed found expected false) := readAfterWrite bad 11
    | throw (IO.userError "the control did not produce the expected mismatching claim")
  if !checkOutputClaim bad 11 badClaim || checkOutputClaim bad 11 (actual,.closed found expected true) then
    throw (IO.userError "a mismatch was incorrectly converted to post-write agreement")
  let cap := releaseStone.text.toByteArray
  let some captured@(posted,.pendingCapture slot v) := readAfterWrite cap 11
    | throw (IO.userError "pending binder readback missing")
  if !checkOutputClaim cap 11 captured || checkOutputClaim cap 11 (posted,.pendingCapture (slot+1) v) ||
      checkOutputClaim cap 11 (posted,.closed v v true) then
    throw (IO.userError "a pending capture accepted a false binder or closed decision")
  IO.println "PASS exact post-write claim, seven physical alterations, mismatch and capture controls, and same-file replay rejection"

#eval claimControls

#print axioms output_claim_checker_recomputes_the_exact_file_result
#print axioms accepted_original_output_claim_has_its_actual_post_write_meaning
#print axioms accepted_post_write_claim_cannot_replay_at_another_original_call
#print axioms checked_closed_output_agrees_iff_original_enum_names_agree
#print axioms checked_pending_capture_has_the_actual_written_parent_binder
#print axioms independent_ground_child_pick_reaches_original_fitted_post_write
#print axioms verified_post_write_uses_the_independent_original_child_ordinal
#print axioms actual_matching_and_mismatching_have_the_same_precomparison_child

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput.ClaimExamples
