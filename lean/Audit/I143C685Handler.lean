import Yulang.I143NestedPoleBarrier685
import Audit.I143C685Structured

namespace Yulang.I143.C685.HandlerAudit
open C682 C683 C684 LayoutAudit
open Yulang.I142.C677 (Declarative)

theorem same_authored : HandlerExact.authored = nest DirectionalAudit.conflicted := rfl
theorem same_input (key : Nat) :
    Actual.input key HandlerExact.authored = Actual.input key (nest DirectionalAudit.conflicted) := rfl
theorem exact_old_ast (key : Nat) (out : CommonEffectRequestGeneration.Computation) :
    Declarative (Actual.input key (nest DirectionalAudit.conflicted)) out ↔
      Core.PresenceGeneration.Comp.le Common.model (HandlerExact.least key) out :=
  HandlerExact.least_exact key out

#guard [0,1,31,233].all fun key =>
  let i := Actual.input key HandlerExact.authored
  (StructuredResume.run i).residual.isSome && (StructuredResume.run i).alternatives.isEmpty

end Yulang.I143.C685.HandlerAudit

open Yulang.I143.C685
#print axioms HandlerExact.localLower
#print axioms HandlerExact.exact_continuation
#print axioms HandlerExact.least_exact
#print axioms HandlerExact.typed_least
#print axioms HandlerExact.value_form
#print axioms HandlerAudit.same_authored
#print axioms HandlerAudit.exact_old_ast
#print axioms NestedPoleBarrier.branches_swap
#print axioms NestedPoleBarrier.view_empty
#print axioms NestedPoleBarrier.result_equivalence
#print axioms NestedPoleBarrier.no_empty_response
#print axioms NestedPoleBarrier.no_closed_response
