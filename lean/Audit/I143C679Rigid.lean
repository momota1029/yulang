import Yulang.I143CertifiedRigid679

namespace Yulang.I143.C679.ActualRigid
open Yulang.I142.C677 (Input infer raw Declarative)
open Yulang.I141.C675 (Resolved eraseZeroUniversals)
open CommonEffectClauseNormalisation (normalise)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open CommonEffectRecursiveSource (Typing)
open CertifiedRigid (checked)
open Yulang.I143.C678.NoRigid (clauseCheck)

def fieldSource (label : Nat) : Input 1 :=
  ⟨[],[],.field label (.record 4 (.lit .bool) .emptyRecord)⟩

def onlyActual (i : Input 1) : Bool :=
  match normalise (eraseZeroUniversals (raw i)) with
  | none => false
  | some cs => !(cs.all clauseCheck) && cs.all checked

#guard onlyActual (fieldSource 4)
#guard (infer (fieldSource 4)).alternatives.length == 1
#guard (infer (fieldSource 5)).alternatives.isEmpty
#guard !(infer (fieldSource 5)).residual.isSome

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem actually_rigid : onlyActual (fieldSource 4) = true := by cbv

theorem field_all (out : Computation) (typed : Declarative (fieldSource 4) out) :
    ∃ a ∈ (infer (fieldSource 4)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out := by
  have yes := actually_rigid
  unfold onlyActual at yes
  split at yes
  · contradiction
  · rename_i cs normal
    exact CertifiedRigid.direct_readback _ ⟨rfl,by simp [fieldSource]⟩
      cs normal (Bool.and_eq_true_iff.mp yes).2 out typed

private def pure (x : Common.Ty) : Computation := Comp.pure Common.model x
private def b : Common.Ty := .base .bool

theorem field_typed : Declarative (fieldSource 4) (pure b) := by
  change Typing [] ([] : List (CommonEffectRecursiveSource.Binding 1))
    (.field 4 (.record 4 (.lit .bool) .emptyRecord)) (pure b)
  refine .field (a := b) (er := Common.rowEmpty) ?_
    ⟨Common.subtype_refl _,Common.rowLe_refl _⟩
  refine .record (a := pure b) (b := pure Common.exactEmpty)
    (.lit ⟨Common.subtype_refl _,Common.rowLe_refl _⟩)
    (.emptyRecord ⟨Common.subtype_refl _,Common.rowLe_refl _⟩)
    Common.exactEmpty_below_width ?_
  exact ⟨Common.common_record_mono 4 (Common.subtype_refl _) Common.exactEmpty_below_width,
    fun _ h => h.elim False.elim False.elim⟩

end Yulang.I143.C679.ActualRigid

#print axioms Yulang.I143.C679.CertifiedRigid.accepted_exact
#print axioms Yulang.I143.C679.CertifiedRigid.checked_readback
#print axioms Yulang.I143.C679.CertifiedRigid.direct_readback
#print axioms Yulang.I143.C679.CertifiedRigid.resumed_readback
#print axioms Yulang.I143.C679.ActualRigid.actually_rigid
#print axioms Yulang.I143.C679.ActualRigid.field_all
#print axioms Yulang.I143.C679.ActualRigid.field_typed
