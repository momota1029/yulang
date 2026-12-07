import Audit.I143C685Handler
import Yulang.I143HandlerFiniteRows685
import Yulang.I143HandlerRowBudget685
import Yulang.I143HandlerPoleBarrier685

namespace Yulang.I143.C685.Runtime
open C682 C683 C684 LayoutAudit

def positive := ActualAudit.recovered ++ UsedAudit.positives ++ SelfAudit.recovered ++ StructuredAudit.positives
def negative : List Actual.Response :=
  [DirectionalAudit.conflicted,ActualAudit.wrappedUnion,SelfAudit.different,UsedAudit.badJoined,
    StructuredAudit.arrowReverse,StructuredAudit.variantWrong,OpenAudit.observed]
def old : List Actual.Response :=
  [DirectionalAudit.domainUse,DirectionalAudit.reversedUse,DirectionalAudit.absorbedMeet,
    OpenAudit.absent,OpenAudit.reversed,OpenAudit.twice]
def inputs (xs : List Actual.Response) :=
  ([0,1,31,233] : List Nat).flatMap fun k => xs.map fun p => Actual.input k (nest p)

#guard (inputs positive).all fun i =>
  (DirectionalResume.run i).residual.isSome &&
  (StructuredResume.run i).alternatives.length == 1 && !(StructuredResume.run i).residual.isSome
#guard (inputs negative).all fun i =>
  (StructuredResume.run i).residual.isSome && (StructuredResume.run i).alternatives.isEmpty
#guard (inputs old).all fun i =>
  (DirectionalResume.run i).alternatives.length == 1 &&
  (StructuredResume.run i).alternatives.length == 1 && !(StructuredResume.run i).residual.isSome
#eval ((inputs positive).length,(inputs negative).length,(inputs old).length)

end Yulang.I143.C685.Runtime

open Yulang.I143.C685
#print axioms HandlerFiniteRows.outer_order
#print axioms HandlerFiniteRows.finite_at
#print axioms HandlerFiniteRows.finite_iff
#print axioms HandlerFiniteRows.no_fixed_menu
#print axioms HandlerFiniteRows.finite_at_iff
#print axioms HandlerFiniteRows.adaptive_cap
#print axioms HandlerRowBudget.counted_cap
#print axioms HandlerPoleBarrier.recover_branch
#print axioms HandlerPoleBarrier.no_closed_argument_producer
#print axioms HandlerPoleBarrier.no_closed_handler_term
#print axioms HandlerPoleBarrier.exact_after_grounding
#print axioms HandlerPoleBarrier.no_closed_argument_readback
