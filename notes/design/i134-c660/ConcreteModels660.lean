import ReadyRecord660

open C659 C659Actual C657Receipt
open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C660
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000

def concreteSource (p : ScopedTypedWhere654) (d : ReadyWhereDict654)
    (site : FileSite) (s : Shape) : Val :=
  (locatedSource p d site s).getD .bottom

def concreteDemand (p : ScopedTypedWhere654) (d : ReadyWhereDict654)
    (site : FileSite) (pat : Pat) : Val :=
  (locatedDemand p d site pat).getD .bottom

/-- The regular value is not an arbitrary same-anchor assignment:
both source reads have returned the actual guarded record. Thus the
remaining solvability test for the concrete archived ready example
is exactly the authored effect E in the actual row. Neither fallback
of the total wrappers is taken at either checked source window. -/
theorem concrete_original_models660 :
    ∃ p t,
      checkJoint active call (actualBundle p t) = true ∧
      receiverAnchor659 p ordinaryDictionary659 (concreteSource p ordinaryDictionary659) =
        regularRecord "n" p.prelude.graph ∧
      demandAnchor659 ordinaryDictionary659 (concreteDemand p ordinaryDictionary659) =
        regularRecord "n" p.prelude.graph ∧
      ∀ r : RowSet,
        pinnedJointModels659 p r (concreteSource p ordinaryDictionary659)
          (concreteDemand p ordinaryDictionary659) ↔ r "E" := by
  obtain ⟨p,t,valid,_,a,b⟩ := ready_actual_record_anchors660
  obtain ⟨p',t',valid',_,solver⟩ := original_E_and_anchor_exact659
  have inj : actualBundle p t = actualBundle p' t' := Option.some.inj
    (((joint_report_exact659 _ _ _).mpr ((checked_joint_exact659 _ _ _).mp valid)).symm.trans
     ((joint_report_exact659 _ _ _).mpr ((checked_joint_exact659 _ _ _).mp valid')))
  have readyEq : some (p,ordinaryDictionary659) = some (p',ordinaryDictionary659) :=
    congrArg (fun j : JointReport => readyOn j.decision) inj
  have w : p = p' := congrArg Prod.fst (Option.some.inj readyEq)
  subst p'
  have src : receiverAnchor659 p ordinaryDictionary659 (concreteSource p ordinaryDictionary659) =
      regularRecord "n" p.prelude.graph := by
    change (locatedSource p ordinaryDictionary659 ordinaryDictionary659.valuePair.receiver
      (resolvedReceiver p)).getD .bottom = _
    rw [a]
    rfl
  have dst : demandAnchor659 ordinaryDictionary659 (concreteDemand p ordinaryDictionary659) =
      regularRecord "n" p.prelude.graph := by
    change (locatedDemand p ordinaryDictionary659 ordinaryDictionary659.valuePair.pattern
      ordinaryDictionary659.selected.head.head.first).getD .bottom = _
    rw [b]
    rfl
  refine ⟨p,t,valid,src,dst,fun r => (solver r _ _).trans ?_⟩
  rw [src,dst]
  exact and_iff_right (RegularInferenceModel.equivalent_refl _ _)

#print axioms concrete_original_models660
end C660
