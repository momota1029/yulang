import CycleFinal660
import NonBorrow660
import ActualReceipt659

open C659 C659Actual C657Receipt C656OrdinaryData C656OrdinaryArgument
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C660
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000

/-- Application of the previously proved abstract anti-borrowing lemma
to the two exact files. The graph projection is definitionally the same,
since the inserted where line is not a row endpoint. -/
theorem archived_and_inserted_where_reject_borrowed_reports660 :
    ∃ x y : JointReport, checkJoint active call x = true ∧ checkJoint files q y = true ∧
      x.rows = y.rows ∧ checkJoint active call y = false ∧ checkJoint files q x = false := by
  obtain ⟨p,t,_,oldKept,checked,_⟩ := actual_joint_ready659
  obtain ⟨r,u,_,newK2,_,run,_,_,_⟩ := original_joint_k2_certificate660
  let x := actualBundle p t
  let y : JointReport := ⟨stagedNoDictionary659 r u,some (makeGraph cycleInput)⟩
  have a : checkJoint active call x = true := checked
  have b : checkJoint files q y = true := (checks_joint_iff_its_computed_report660 _ _ _).mpr run
  have ordinaryA : ordinaryTyped x.decision = some p := rfl
  have ordinaryB : ordinaryTyped y.decision = some r := rfl
  have dec : p.decision ≠ r.decision := by rw [oldKept,newK2]; decide
  obtain ⟨opposite1,opposite2⟩ := different_ordinary_results_cannot_be_borrowed660
    a b ordinaryA ordinaryB dec
  exact ⟨x,y,a,b,rfl,opposite1,opposite2⟩

#print axioms archived_and_inserted_where_reject_borrowed_reports660
end C660
