import Yulang.I143TwoIndexSend689

namespace Yulang.I143.C689.TwoIndexAudit
open Yulang.I143.C687
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)

def separatedTable (A : Common.Ty) :=
  [FixedSend.sig 12 A,FixedSend.sig 19 .top,FixedSend.sig 12 A]

theorem nonadjacent (A : Common.Ty) (out : CommonEffectRequestGeneration.Computation) :
    Typing (separatedTable A) [] (TwoIndexSend.lambda 2 0) out ↔
      Comp.le Common.model (FixedSend.minimum 12 A) out :=
  TwoIndexSend.lambda_exact _ _ _ _ _ rfl rfl _

end Yulang.I143.C689.TwoIndexAudit
#print axioms Yulang.I143.C689.TwoIndexSend.body_exact
#print axioms Yulang.I143.C689.TwoIndexSend.lambda_exact
#print axioms Yulang.I143.C689.TwoIndexAudit.nonadjacent
