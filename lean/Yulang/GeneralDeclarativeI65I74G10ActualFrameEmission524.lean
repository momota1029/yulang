import Yulang.GeneralDeclarativeI65I74G10OriginalForest524
import Yulang.GeneralDeclarativeI65I74G10ActualBody524

set_option maxHeartbeats 61000000
set_option maxRecDepth 55000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open WholeMerge517 WholeMerge517.Fixture
open RetainedFull445 (FullProblem)
open ResidualScope508
open CandidateTape485

def originalMultiChildFrame524 : PhysicalOriginalFrame509 multiSourceProblem524 :=
  let prior := multiSourceSelectedChild524
  ⟨literalPlainChild518,⟨multiSourceChildFrame524,prior.tape,prior.picked,prior.origin,
    prior.ordinal,prior.node.checked,fun _ _ => rfl⟩⟩

def emitActualMultiFrames524 (frames : List (PhysicalOriginalFrame509 multiSourceProblem524))
    (hole : Option Nat := none) : Option Checker408.Result := do
  let (coords,receipt) ← produceOpenSignedReceipt519 multiSourceProblem524 multiGuardedChecked524
    openLowerDefinedPositions519 openLowerDefinedRel519 outerPermission520
  emitG10FromOriginalFrames524 (multiSourceReader524 hole) frames multiGuardedChecked524
    openLowerDefinedPositions519 openLowerDefinedRel519 coords outerPermission520 receipt

theorem actual_multi_rival_frames_emit_the_original_report_without_winner_numbers_report_or_forest524 :
    (emitActualMultiFrames524 [originalMultiChildFrame524]).isSome = true ∧
    (emitActualMultiFrames524 [originalMultiChildFrame524]).map (fun r =>
      GeneralDeclarativeWitnessTree349.eqTree r.tree multiSourceReport524.tree &&
      GeneralDeclarativeWitnessTree349.eqResult r.verdict multiSourceReport524.verdict &&
      WhereAssociated432.compareWrites432 r.writes multiSourceReport524.writes) = some true := by
  decide +kernel

theorem no_missing_or_duplicate_literal_child_or_unread_candidate_is_an_automatic_selected_report524 :
    (emitActualMultiFrames524 []).isSome = false ∧
    (emitActualMultiFrames524 [originalMultiChildFrame524,originalMultiChildFrame524]).isSome = false ∧
    (emitActualMultiFrames524 [originalMultiChildFrame524] (some 0)).isSome = false ∧
    (emitActualMultiFrames524 [originalMultiChildFrame524] (some 2)).isSome = false := by
  decide +kernel

theorem automatic_multi_rival_frame_report_is_the_exact_physical_result524 :
    emitActualMultiFrames524 [originalMultiChildFrame524] = some multiSourceReport524 := by
  obtain ⟨r,h,yes⟩ := Option.map_eq_some_iff.mp
    actual_multi_rival_frames_emit_the_original_report_without_winner_numbers_report_or_forest524.2
  simp only [Bool.and_eq_true,GeneralDeclarativeWitnessTree349.eq_tree,
    GeneralDeclarativeWitnessTree349.eq_result,WhereAssociated432.compare_writes_exact432] at yes
  obtain ⟨⟨tree,verdict⟩,writes⟩ := yes
  have exact : r = multiSourceReport524 := by
    cases r
    simp only at tree verdict writes
    subst_vars
    rfl
  exact exact ▸ h

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
