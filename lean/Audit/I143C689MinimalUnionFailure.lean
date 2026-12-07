import Yulang.I143MinimalUnionCounterexample689
import Audit.I143C689NotLeast

namespace Yulang.I143.C689.MinimalUnionFailureAudit
open Yulang.I143.C687
open MinimalUnionCounterexample
open Yulang.I142.C677

#guard rejected input
#guard normalized_trace == some [(1,0)]
#guard (infer control).alternatives.length == 1 && !(infer control).residual.isSome

theorem same_actual_ast : input.body = control.body := rfl
theorem minimal_failure_if_rejected (seen : rejected input = true) :
    ¬ C678.ResolvedRecursiveCoreCompletenessI143C678 :=
  contradiction_if_frozen_rejects ((rejected_flag_exact input).mp seen)

end Yulang.I143.C689.MinimalUnionFailureAudit
#print axioms Yulang.I143.C689.MinimalUnionCounterexample.well_kind
#print axioms Yulang.I143.C689.MinimalUnionCounterexample.typed
#print axioms Yulang.I143.C689.MinimalUnionCounterexample.raw_witness
#print axioms Yulang.I143.C689.MinimalUnionCounterexample.normalized_input_has_model
#print axioms Yulang.I143.C689.MinimalUnionCounterexample.rejected_when_normalized_empty
#print axioms Yulang.I143.C689.MinimalUnionCounterexample.contradiction_if_frozen_rejects
#print axioms Yulang.I143.C689.MinimalUnionFailureAudit.same_actual_ast
#print axioms Yulang.I143.C689.MinimalUnionFailureAudit.minimal_failure_if_rejected
