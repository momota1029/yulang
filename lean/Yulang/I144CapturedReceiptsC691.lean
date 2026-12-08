import Yulang.I144CapturedQuoteC691
import Yulang.I144GroundControlsC691
import Yulang.I144UniqueWorklistC691

/-! Split kernel checks: verify the generated clauses before checking each
certificate. The explicit clauses are audit receipts, not solver inputs to
the published entry or new cases in its implementation. -/
namespace Yulang.I144.C691.CapturedReceipts
open C690.Fragment (F)
open C691.DirectGround (RawPacket directTest directTest_exact)
open C691.GroundControls (certified_image)
open C691.CapturedQuote
open C691.CapturedProof (input selected leftCount)
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)
open CommonEffectClauseNormalisation (normalise)
open Yulang.I141.C675 (eraseZeroUniversals solveClause)
open Yulang.I143.C679
open Yulang.I143.C689

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem left_check : CertifiedRigid.checked bothLeft = true := rfl
theorem right_check : CertifiedRigid.checked bothRight = true := rfl
theorem actual_raw : RawPacket (input [false,true]) [bothLeft,bothRight] := rfl
theorem actual_left : normalise (eraseZeroUniversals (selected [false,true])) = some [bothLeft] := rfl

end Yulang.I144.C691.CapturedReceipts
