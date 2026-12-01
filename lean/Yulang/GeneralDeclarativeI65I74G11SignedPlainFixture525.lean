import Yulang.GeneralDeclarativeI65I74G11SignedPlainSyntax525
import Yulang.GeneralDeclarativeI65I74G10FullAutomaticFixture524

set_option maxHeartbeats 67000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open WholeMerge517 WholeMerge517.Fixture
open OriginalElection524 OriginalElection524.Fixture
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485
open ResidualScope508 (PhysicalOriginalFrame509)

def atlasFreeTypedSignedPlainChild525 : PhysicalOriginalFrame509 multiGuardedProblem524 :=
  let old := multiSourceSelectedChild524
  ⟨literalPlainChild518,⟨multiSourceChildFrame524,old.tape,old.picked,old.origin,old.ordinal,
    old.node.checked,fun _ _ => rfl⟩⟩
def atlasFreeTypedSignedPlainFrame525 : PlainFrameInput524 multiGuardedProblem524 :=
  ⟨multiGuardedFrame524,multi_guarded_winner_is_ready_at_new_actual_ordinal524⟩
def atlasFreeTypedSignedPlainReader525 (frames : List (PlainFrameInput524 multiGuardedProblem524)) :
    G09OriginalReader522 multiGuardedLedger524 :=
  automaticPlainOrGuarded524 multiGuardedLedger524 frames (fun _ _ _ _ => none)

def runAtlasFreeSignedPlain525 (frames : List (PlainFrameInput524 multiGuardedProblem524))
    (kids : List (PhysicalOriginalFrame509 multiGuardedProblem524)) : Option Checker408.Result := do
  let (coords,receipt) ← multiGuardedReceipt524
  emitSignedPlainSyntax525 (atlasFreeTypedSignedPlainReader525 frames) multiGuardedChecked524
    openLowerDefinedPositions519 openLowerDefinedRel519 coords outerPermission520 receipt kids

theorem genuine_signed_original_plain_rivals_and_where_child_generate_the_exact_G11_write_from_syntax525 :
    multiGuardedBits524 = some [(1,false),(2,false),(3,false)] ∧
    (readLiteralG08Body518 (s := multiGuardedProblem524.old.state) multiGuardedFrame524
      multi_guarded_winner_is_ready_at_new_actual_ordinal524.identified).isSome = false ∧
    (runAtlasFreeSignedPlain525 [atlasFreeTypedSignedPlainFrame525] [atlasFreeTypedSignedPlainChild525]).map (fun r =>
      GeneralDeclarativeWitnessTree349.eqTree r.tree multiSourceReport524.tree &&
      GeneralDeclarativeWitnessTree349.eqResult r.verdict multiSourceReport524.verdict &&
      WhereAssociated432.compareWrites432 r.writes multiSourceReport524.writes) = some true := by
  decide +kernel

theorem the_real_signed_plain_case_refuses_absent_head_and_original_where_frames525 :
    (runAtlasFreeSignedPlain525 [] [atlasFreeTypedSignedPlainChild525]).isSome = false ∧
    (runAtlasFreeSignedPlain525 [atlasFreeTypedSignedPlainFrame525] []).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
