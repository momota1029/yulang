import Yulang.I143FamilyLocalBarrier688
import Audit.I143C687FixedSendAudit

namespace Yulang.I143.C688.FamilyBarrierAudit
open Yulang.I143.C687
open FamilyLocalBarrier
open Yulang.I142.C677 (Declarative infer)
open C679.LetEta (comp_refl)

def key : Nat := 71
theorem declared : (input key).Admissible := ⟨rfl,by decide⟩
theorem survives_bot : Declarative (input key) (minimal key) :=
  (source_exact key _).mpr (comp_refl _)
theorem same_body : (input key).body = (FixedSend.input key (.base .int)).body :=
  same_ast _ _
theorem separates : ¬ Declarative (input key) (FixedSend.minimum key (.base .int)) ∧
    (Declarative (FixedSend.input key (.base .int)) (FixedSend.minimum key (.base .int))) :=
  ⟨int_lost key,same_source_int_survives_fixed key⟩

#guard !(infer (input key)).residual.isSome && (infer (input key)).alternatives.length == 1
#guard (infer (FixedSend.input key (.base .int))).alternatives.length == 1


theorem no_instance_is_fixed (a : Yulang.I141.C675.Alternative 1)
    (returned : a ∈ (infer (input key)).alternatives)
    (rr : a.RParameters) (vv : a.VParameters) :
    ¬ Common.CompEquivalent (a.instantiate rr vv) (FixedSend.minimum key (.base .int)) := by
  intro equal
  have actual := Yulang.I142.C677.resolved_recursive_core_sound142 _ (input key) declared a returned rr vv
  exact int_lost key ((Subsumption.equivalent _ _ _ equal).mp actual)

end Yulang.I143.C688.FamilyBarrierAudit

#print axioms Yulang.I143.C688.FamilyLocalBarrier.same_ast
#print axioms Yulang.I143.C688.FamilyLocalBarrier.request_lower
#print axioms Yulang.I143.C688.FamilyLocalBarrier.request_typed
#print axioms Yulang.I143.C688.FamilyLocalBarrier.arm_bounds
#print axioms Yulang.I143.C688.FamilyLocalBarrier.body_exact
#print axioms Yulang.I143.C688.FamilyLocalBarrier.source_exact
#print axioms Yulang.I143.C688.FamilyLocalBarrier.fixed_answer_lost
#print axioms Yulang.I143.C688.FamilyLocalBarrier.fixed_cannot_reproduce_local_minimum
#print axioms Yulang.I143.C688.FamilyLocalBarrier.int_models_incomparable
#print axioms Yulang.I143.C688.FamilyBarrierAudit.survives_bot
#print axioms Yulang.I143.C688.FamilyBarrierAudit.separates

#print axioms Yulang.I143.C688.FamilyBarrierAudit.no_instance_is_fixed
