import Yulang.I143MultiRigidTrial679

namespace Yulang.I143.C679.ActualJoinAndDense

open Yulang.I142.C677 (Input infer Declarative)
open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectClauseNormalisation (normalise)
open MultiRigidTrial (prepare resume exactCheck checked_readback)

def choose : Declaration Empty :=
  ⟨2,31,[],.pair (.var (.inr 0)) (.var (.inr 1)),.var (.inr 0)⟩
def source (arm : Resolved 1) : Input 1 :=
  ⟨[choose], [], .handler .all 0 (.request 0 (.pair (.lit .bool) (.lit .bool))) (.var 0) arm⟩

def recCase : Input 1 := source (.pair (.record 4 (.var 0) .emptyRecord) (.var 1))
def tagCase : Input 1 := source (.pair (.variant 4 (.var 0)) (.var 1))
def branchCase : Input 1 := source (.branch (.lit .bool)
  (.pair (.var 0) (.var 1)) (.pair (.var 1) (.var 0)))

def sizes (input : Input 1) : List (Nat × Nat) :=
  match (infer input).residual with
  | none => []
  | some f => ((normalise (prepare f)).getD []).map (fun c => (c.locals,(DenseClauses.compact c).locals))

#guard sizes branchCase == [(2369,13)]
#guard (resume branchCase).alternatives.length == 1
#guard (resume recCase).alternatives.length == 1
#guard (resume tagCase).alternatives.length == 1
#guard !(resume branchCase).residual.isSome
#guard !(resume recCase).residual.isSome
#guard !(resume tagCase).residual.isSome
#guard exactCheck branchCase

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 9000000 in
theorem rec_check : exactCheck recCase = true := by cbv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 9000000 in
theorem tag_check : exactCheck tagCase = true := by cbv

theorem rec_all (out : Computation) (typed : Declarative recCase out) :
    ∃ a ∈ (resume recCase).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  checked_readback recCase rec_check out typed

theorem tag_all (out : Computation) (typed : Declarative tagCase out) :
    ∃ a ∈ (resume tagCase).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  checked_readback tagCase tag_check out typed

end Yulang.I143.C679.ActualJoinAndDense

#print axioms Yulang.I143.C679.JoinTrees.record_union_group
#print axioms Yulang.I143.C679.JoinTrees.Tree.universal
#print axioms Yulang.I143.C679.JoinSplice.gather_exact
#print axioms Yulang.I143.C679.JoinSplice.splitType_exact
#print axioms Yulang.I143.C679.JoinSplice.pass_exact
#print axioms Yulang.I143.C679.JoinSplice.clean_exact
#print axioms Yulang.I143.C679.DenseClauses.compact_exact
#print axioms Yulang.I143.C679.ActualJoinAndDense.rec_check
#print axioms Yulang.I143.C679.ActualJoinAndDense.tag_check
#print axioms Yulang.I143.C679.ActualJoinAndDense.rec_all
#print axioms Yulang.I143.C679.ActualJoinAndDense.tag_all
