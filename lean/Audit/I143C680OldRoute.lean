import Yulang.I143RecheckReject680
import Yulang.I143AxisFamily680

namespace Yulang.I143.C680.OldRouteAudit
open Yulang.I142.C677 (Input infer raw)
open Yulang.I141.C675 (eraseZeroUniversals)
open CommonEffectClauseNormalisation (normalise)

def source : Input 1 := AxisFamily.input 31 (AnnotatedFamily.ar .bottom .top) .bottom [71]
def plain := eraseZeroUniversals (raw source)
def old := CommonEffectPreparedGeneration.prepare plain
#guard match infer source with | .rejected => true | _ => false
#guard match RecheckReject.ancestor source with | .rejected => true | _ => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 16000000 in
theorem no_plain_clauses : (normalise plain).isNone = true := by cbv

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 19000000 in
theorem old_fallback_clauses : (normalise old).isSome = true := by cbv

#print axioms no_plain_clauses
#print axioms old_fallback_clauses
end Yulang.I143.C680.OldRouteAudit
