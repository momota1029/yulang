import Yulang.I143GuardedFinish679
import Yulang.I143MixedPairShape678

namespace Yulang.I143.C679.GuardedFinishAudit

open Yulang.I142.C677 (Input)
open CommonEffectRequestGeneration (Declaration)
open Core.PresenceGeneration (TyTerm)


private def t : TyTerm (Empty ⊕ Fin 1) := .var (.inr 0)
private def ar (a b : TyTerm (Empty ⊕ Fin 1)) : TyTerm (Empty ⊕ Fin 1) :=
  .arrow a .empty b .empty
private def related : Declaration Empty := ⟨1,31,[],t,ar (ar t t) t⟩
private def pending : Input 1 := ⟨[related],[],.handler .all 0
  (.letE (.request 0 (.lit .bool)) (.lit .unit)) (.lam (.lit .unit)) (.var 1)⟩

#guard (GuardedFinish.resume Yulang.I143.C678.MixedShape.input).alternatives.length == 1
#guard (GuardedFinish.resume pending).residual.isSome
#guard (GuardedFinish.resume pending).alternatives.isEmpty

end Yulang.I143.C679.GuardedFinishAudit

#print axioms Yulang.I143.C679.GuardedFinish.resume_sound
#print axioms Yulang.I143.C679.GuardedFinish.pending_exact
#print axioms Yulang.I143.C679.GuardedFinish.rejected_after_deferred
