import Yulang.I143GuardedUnionBridge689
import Audit.I143C689GuardAudit

namespace Yulang.I143.C689.GuardedUnionBridgeAudit
open Yulang.I143.C687
open FamilyNormalAudit (chain table written actual_pending)
open FiniteUnionWitness (reify)
open UnionResumeAudit (repaired actual_union_resume)
open Core.PresenceGeneration (Comp extend)
open CommonEffectRequestGeneration (Computation)

#guard (UnsupportedGrammar.run repaired.core).residual.isSome
#guard (UnsupportedGrammar.run repaired.core).alternatives.isEmpty

theorem actual_residual_exact (f : C681.EnvelopeResume.F 1)
    (got : UnsupportedGrammar.run repaired.core = .deferred f) (c : Computation) :
    f.Holds (extend Empty.elim c) ↔ Comp.le Common.model repaired.minimal c :=
  GuardedUnionBridge.residual_iff_returned_models table written chain (reify chain)
    actual_pending repaired actual_union_resume f got c

end Yulang.I143.C689.GuardedUnionBridgeAudit
#print axioms Yulang.I143.C689.GuardedUnionBridge.residual_iff_returned_models
#print axioms Yulang.I143.C689.GuardedUnionBridge.residual_has_the_returned_minimum
#print axioms Yulang.I143.C689.GuardedUnionBridgeAudit.actual_residual_exact
