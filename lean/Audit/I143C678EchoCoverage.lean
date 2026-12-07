import Yulang.I143NoRigidRecovery678

namespace Yulang.I143.C678.EchoActual

open Yulang.I142.C677 (Input infer Declarative)
open CommonEffectRequestGeneration (Declaration Computation)

private def echo : Declaration Empty := ⟨1,31,[],.var (.inr 0),.var (.inr 0)⟩
def sample : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.app (.var 1) (.var 0))⟩

private def check : Bool :=
  match infer sample with
  | .deferred f =>
    match CommonEffectClauseNormalisation.normalise (ScopedTrial.prepare f) with
    | none => false
    | some cs => cs.length == 1 && cs.all NoRigid.clauseCheck
  | _ => false

#guard check

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem check_true : check = true := by
  cbv

/-- All declared results of this actual echo example are recovered by the
trial. No ambient success or chosen scheme is a premise. -/
theorem echo_all (out : Computation) (h : Declarative sample out) :
    ∃ a ∈ (ScopedTrial.resume sample).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  have actual := check_true
  unfold check at actual
  split at actual
  next f pending =>
    split at actual
    · contradiction
    · rename_i clauses normal
      exact NoRigid.recovers_checked sample f pending clauses normal (Bool.and_eq_true_iff.mp actual).2 out h
  next => contradiction

end Yulang.I143.C678.EchoActual

#print axioms Yulang.I143.C678.EchoActual.check_true
#print axioms Yulang.I143.C678.EchoActual.echo_all
