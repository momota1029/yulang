import Yulang.I143RepeatedResidual680

namespace Yulang.I143.C680.RepeatedResidualAudit
open Yulang.I142.C677 (Input Declarative)
open CommonEffectFormula (Formula)
open Yulang.I141.C675 (Outcome)

def arities : {α : Type} → Formula 1 α → List Nat
  | _, .forallTypes n body => n :: arities body
  | _, .existsTypes _ body => arities body
  | _, .existsSlot body => arities body
  | _, .and a b => arities a ++ arities b
  | _, .or a b => arities a ++ arities b
  | _, .core _ | _, .rowLe .. => []

def repeated : Input 1 := FreeAxisFamily.input 31 0 1
def actual (o : Outcome 1) : Option (List Nat) := o.residual.map arities

#guard actual (CheckedContradiction.resume repeated) = some [2]
#guard actual (RepeatedResidual.resume repeated) = some [1]
#guard (RepeatedResidual.resume repeated).alternatives.isEmpty

/- Check the compactor on the actual ancestor residual, not only on
a synthetic atom handed directly to its rule. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 18000000 in
theorem actual_lowered : actual (RepeatedResidual.resume repeated) = some [1] := by cbv

theorem typed : Declarative repeated (.top,Common.rowEmpty) := by
  apply (FreeAxisFamily.family_exact 31 0 1 _).mpr
  intro ls
  exact CommonEffectTypeNormalisation.subtype_top _

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 10000000 in
theorem old_alternatives : (RecheckReject.resume repeated).alternatives.isEmpty = true := by cbv

theorem still_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => RepeatedResidual.resume) := by
  intro contract
  have ok : repeated.Admissible := ⟨rfl,by simp [repeated,FreeAxisFamily.input]⟩
  obtain ⟨a,found,_,_,_⟩ := contract _ repeated ok _ typed
  unfold RepeatedResidual.resume CheckedContradiction.resume at found
  rw [RepeatedResidual.finish_alternatives,CheckedContradiction.finalise_alternatives,
    List.isEmpty_iff.mp old_alternatives] at found
  exact List.not_mem_nil found

end Yulang.I143.C680.RepeatedResidualAudit

#print axioms Yulang.I143.C680.RepeatedResidual.factor_exact
#print axioms Yulang.I143.C680.RepeatedResidual.pending_models
#print axioms Yulang.I143.C680.RepeatedResidual.resume_sound
#print axioms Yulang.I143.C680.RepeatedResidual.resume_pending
#print axioms Yulang.I143.C680.RepeatedResidual.rejected_sound
#print axioms Yulang.I143.C680.RepeatedResidualAudit.actual_lowered
#print axioms Yulang.I143.C680.RepeatedResidualAudit.still_not_complete
