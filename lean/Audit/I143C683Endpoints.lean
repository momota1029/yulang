import Yulang.I143EndpointPipeline683
import Audit.I143C683Compatible

namespace Yulang.I143.C683.EndpointAudit

open C682 EndpointBounds
open Common (Ty Subtype)
open C680.FreeAxisFamily (ar localTy)
open CommonEffectRequestGeneration (Computation)
open LayoutAudit LatticeAudit

def rigidArrow : Actual.Response := ar .top (.base .bool)
def mixedPayload : Actual.Response := .union (localTy 0) rigidArrow
def parsed := EndpointDecoder.decode mixedPayload

theorem parses : parsed.isSome = true := by cbv
def result := parsed.get parses

theorem endpoint_lower (e : Empty → Computation) (q : Ty) :
    Subtype q ((result.val.pol false).eval Common.model e) ↔
      ∀ v, Subtype q (mixedPayload.eval Common.model (CommonEffectRequestGeneration.localEnv e v)) := by
  simpa only [result.property] using result.val.lower e q

theorem endpoint_upper (e : Empty → Computation) (q : Ty) :
    Subtype ((result.val.pol true).eval Common.model e) q ↔
      ∀ v, Subtype (mixedPayload.eval Common.model (CommonEffectRequestGeneration.localEnv e v)) q := by
  simpa only [result.property] using result.val.upper e q

theorem both_polarities_not_guessed :
    (EndpointDecoder.decode (ar a a)).isNone = true := by cbv

#guard (EndpointPipeline.run (actual closedMismatch)).residual.isSome
#guard (EndpointPipeline.run (actual mixedFrames)).residual.isSome

end Yulang.I143.C683.EndpointAudit

#print axioms Yulang.I143.C683.EndpointBounds.Expr.monotone
#print axioms Yulang.I143.C683.EndpointBounds.Expr.lower_exact
#print axioms Yulang.I143.C683.EndpointBounds.Expr.upper_exact
#print axioms Yulang.I143.C683.EndpointDecoder.decode
#print axioms Yulang.I143.C683.EndpointRewrite.pass_exact
#print axioms Yulang.I143.C683.EndpointPipeline.pending_exact
#print axioms Yulang.I143.C683.EndpointAudit.endpoint_lower
#print axioms Yulang.I143.C683.EndpointAudit.endpoint_upper
#print axioms Yulang.I143.C683.EndpointAudit.both_polarities_not_guessed
