import Yulang.I143MultiRigidTrial679
import Yulang.I143ScopedResumeTrial678

namespace Yulang.I143.C679.ActualMultiRigid

open Yulang.I142.C677 (Input infer Declarative)
open MultiRigidTrial (resume exactCheck checked_readback)
open CommonEffectRequestGeneration (Computation Declaration)
open Core.PresenceGeneration (Comp)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)

def choose : Declaration Empty :=
  ⟨2,31,[],.pair (.var (.inr 0)) (.var (.inr 1)),.var (.inr 0)⟩

def source (arm : Resolved 1) : Input 1 :=
  ⟨[choose], [], .handler .all 0 (.request 0 (.pair (.lit .bool) (.lit .bool))) (.var 0) arm⟩

def forward : Input 1 := source (.pair (.var 0) (.var 1))
def reverse : Input 1 := source (.pair (.var 1) (.var 0))
def projection : Input 1 := source (.pair (.fst (.var 0)) (.var 1))

#guard (infer forward).residual.isSome
#guard (infer reverse).residual.isSome
#guard (infer projection).residual.isSome
#guard (resume forward).alternatives.length == 1
#guard (resume reverse).alternatives.length == 1
#guard (resume projection).alternatives.length == 1
#guard !(resume forward).residual.isSome
#guard !(resume reverse).residual.isSome
#guard !(resume projection).residual.isSome
#guard (resume (source (.app (.lit .bool) (.var 0)))).alternatives.isEmpty

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 6000000 in
theorem forward_check : exactCheck forward = true := by cbv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 6000000 in
theorem reverse_check : exactCheck reverse = true := by cbv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 6000000 in
theorem projection_check : exactCheck projection = true := by cbv

theorem forward_all (out : Computation) (typed : Declarative forward out) :
    ∃ a ∈ (resume forward).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  checked_readback forward forward_check out typed

theorem reverse_all (out : Computation) (typed : Declarative reverse out) :
    ∃ a ∈ (resume reverse).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  checked_readback reverse reverse_check out typed

theorem projection_all (out : Computation) (typed : Declarative projection out) :
    ∃ a ∈ (resume projection).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out :=
  checked_readback projection projection_check out typed

private def sig := CommonEffectDeclarationInterpretation.interpret Empty.elim choose
private def coinRow : Common.Row := (CommonSignedRows.commonAlgebra 1).head 31
private def b : Common.Ty := .base .bool
private def pure (t : Common.Ty) : Computation := Comp.pure Common.model t
private def requested : Computation := (b, coinRow)
private def cont (a : Common.Ty) : Common.Ty := Common.arrow a Common.rowEmpty b coinRow

def witness : Computation :=
  (.union b (Common.pair (Common.pair .top .top) (cont .bottom)), Common.rowEmpty)

private theorem refl (c : Computation) : Comp.le Common.model c c :=
  ⟨Common.subtype_refl _, Common.rowLe_refl _⟩

/-- The two-parameter AST has an independent declarative witness. Both
parameters are present in the payload; only the first is the domain of k. -/
theorem forward_typed : Declarative forward witness := by
  change Typing [sig] [] (.handler .all 0 (.request 0 (.pair (.lit .bool) (.lit .bool)))
    (.var 0) (.pair (.var 0) (.var 1))) witness
  let k (ls : Fin sig.locals → Common.Ty) :=
    Comp.arrow Common.model (pure (sig.output ls)) requested
  let op (ls : Fin sig.locals → Common.Ty) := pure (Common.pair (sig.input ls) (k ls))
  refine .handler (signature := sig) (input := requested) (returned := pure b)
    (operated := op) rfl rfl ?_ ?_ ?_ ?_ ?_
  · refine .request (signature := sig) (locals := fun _ => b) (payloadRow := Common.rowEmpty)
      rfl ?_ (Common.subtype_refl _) ?_
    · refine .pair (a := pure b) (b := pure b) (.lit (refl _)) (.lit (refl _)) ?_
      exact ⟨Common.subtype_refl _, fun _ ho => ho.elim False.elim False.elim⟩
    · intro o ho
      exact ho.elim False.elim (fun h => h.elim id False.elim)
  · exact .var rfl (.mono (refl _))
  · intro ls
    refine .pair (a := pure (sig.input ls)) (b := pure (k ls)) (.var rfl (.mono (refl _)))
      (.var rfl (.mono (refl _))) ?_
    exact ⟨Common.subtype_refl _, fun _ ho => ho.elim False.elim False.elim⟩
  · intro ls
    apply (CommonEffectUniversalArms.union_le_iff _ _ _).mpr
    have inj := (CommonEffectUniversalArms.union_le_iff
      b (Common.pair (Common.pair .top .top) (cont .bottom)) witness.1).mp
        (Common.subtype_refl witness.1)
    refine ⟨inj.1, Common.subtype_trans ((Common.common_pair_iff _ _ _ _).mpr ⟨?_,?_⟩) inj.2⟩
    · exact (Common.common_pair_iff _ _ _ _).mpr
        ⟨CommonEffectTypeNormalisation.subtype_top _,CommonEffectTypeNormalisation.subtype_top _⟩
    · exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨CommonEffectTypeNormalisation.bottom_subtype _,Common.rowLe_refl _,
          Common.subtype_refl _,Common.rowLe_refl _⟩
  · intro ls o ho
    rcases ho with residual | empty | empty
    · obtain ⟨src,member,same⟩ := residual.1
      have raw : src = Directed.raw 31 := by
        simpa [CommonSignedRows.commonAlgebra, CommonSignedRows.embedRow] using member
      subst src
      rw [← same] at residual
      exact False.elim (residual.2 ((CommonSignedRows.encode_capturable_iff _ _).mpr
        ⟨List.mem_cons_self, fun _ => rfl⟩))
    · exact empty.elim
    · exact empty.elim

theorem forward_recovers_witness :
    ∃ a ∈ (resume forward).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) witness :=
  forward_all witness forward_typed

end Yulang.I143.C679.ActualMultiRigid

#print axioms Yulang.I143.C679.MultiRigidTree.check_exact
#print axioms Yulang.I143.C679.MultiRigidTree.universal_exact
#print axioms Yulang.I143.C679.MultiRigidTree.Tree.two_tests
#print axioms Yulang.I143.C679.MultiRigidFactor.factor_exact
#print axioms Yulang.I143.C679.MultiRigidFactor.compact_exact
#print axioms Yulang.I143.C679.MultiRigidFactor.pass_exact
#print axioms Yulang.I143.C679.MultiRigidTrial.prepare_exact
#print axioms Yulang.I143.C679.MultiRigidTrial.resume_sound
#print axioms Yulang.I143.C679.MultiRigidTrial.pending_exact
#print axioms Yulang.I143.C679.MultiRigidTrial.checked_readback
#print axioms Yulang.I143.C679.ActualMultiRigid.forward_check
#print axioms Yulang.I143.C679.ActualMultiRigid.reverse_check
#print axioms Yulang.I143.C679.ActualMultiRigid.projection_check
#print axioms Yulang.I143.C679.ActualMultiRigid.forward_all
#print axioms Yulang.I143.C679.ActualMultiRigid.reverse_all
#print axioms Yulang.I143.C679.ActualMultiRigid.projection_all
#print axioms Yulang.I143.C679.ActualMultiRigid.forward_typed
#print axioms Yulang.I143.C679.ActualMultiRigid.forward_recovers_witness
