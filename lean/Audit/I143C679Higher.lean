import Yulang.I143MultiRigidTrial679

namespace Yulang.I143.C679.ActualHigher
open Yulang.I142.C677 (Input infer Declarative)
open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Computation Declaration)
open MultiRigidTrial (resume exactCheck checked_readback)

private def coDecl : Declaration Empty :=
  ⟨1,31,[],.arrow (.var (.inr 0)) .empty (.var (.inr 0)) .empty,.var (.inr 0)⟩
private def contraDecl : Declaration Empty :=
  ⟨1,31,[],.var (.inr 0),.arrow (.var (.inr 0)) .empty (.var (.inr 0)) .empty⟩
private def pairDecl : Declaration Empty :=
  ⟨2,31,[],.pair (.var (.inr 0)) (.var (.inr 1)),.pair (.var (.inr 0)) (.var (.inr 1))⟩

private def handler (decl : Declaration Empty) (arg : Resolved 1) : Input 1 :=
  ⟨[decl], [], .handler .all 0 (.request 0 arg) (.var 0) (.pair (.var 0) (.var 1))⟩

def covariant : Input 1 := handler coDecl (.lam (.var 0))
def contravariant : Input 1 := handler contraDecl (.lit .bool)
def pairDomain : Input 1 := handler pairDecl (.pair (.lit .bool) (.lit .bool))

#guard (infer covariant).residual.isSome
#guard (infer contravariant).residual.isSome
#guard (infer pairDomain).residual.isSome
#guard (resume covariant).alternatives.length == 1
#guard (resume contravariant).alternatives.length == 1
#guard (resume pairDomain).alternatives.length == 1
#guard !(resume covariant).residual.isSome
#guard !(resume contravariant).residual.isSome
#guard !(resume pairDomain).residual.isSome

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 12000000 in
theorem covariant_check : exactCheck covariant = true := by cbv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 12000000 in
theorem contravariant_check : exactCheck contravariant = true := by cbv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 12000000 in
theorem pairDomain_check : exactCheck pairDomain = true := by cbv

theorem covariant_all (out : Computation) (typed : Declarative covariant out) :
    ∃ a ∈ (resume covariant).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  checked_readback covariant covariant_check out typed

theorem contravariant_all (out : Computation) (typed : Declarative contravariant out) :
    ∃ a ∈ (resume contravariant).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  checked_readback contravariant contravariant_check out typed

theorem pairDomain_all (out : Computation) (typed : Declarative pairDomain out) :
    ∃ a ∈ (resume pairDomain).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  checked_readback pairDomain pairDomain_check out typed

end Yulang.I143.C679.ActualHigher

#print axioms Yulang.I143.C679.ArrowJoin.join
#print axioms Yulang.I143.C679.MeetExtrema.inner_extrema_meet
#print axioms Yulang.I143.C679.MultiRigidTree.Domain.meet_exact
#print axioms Yulang.I143.C679.ActualHigher.covariant_check
#print axioms Yulang.I143.C679.ActualHigher.contravariant_check
#print axioms Yulang.I143.C679.ActualHigher.pairDomain_check
#print axioms Yulang.I143.C679.ActualHigher.covariant_all
#print axioms Yulang.I143.C679.ActualHigher.contravariant_all
#print axioms Yulang.I143.C679.ActualHigher.pairDomain_all
