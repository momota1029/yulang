import ActualIngress659
import OrdinaryReady
import ReadyWire659

open C657Receipt
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659Actual
open C659

def actualDecision (p : ScopedTypedWhere654) (t : ReleaseTokens654) : FinalView655 :=
  stagedOrdinaryView656 ⟨⟨.elected p,some (.string C656OrdinaryReady.dictionary)⟩,some t⟩

def actualBundle (p : ScopedTypedWhere654) (t : ReleaseTokens654) : JointReport :=
  ⟨actualDecision p t,some (makeGraph activeInput)⟩

/-- The actual authored release, dict and ordinary decision are from
the pre-existing independently certified source. This new check
additionally attests the same source's exact ordered row graph. -/
theorem actual_joint_ready659 :
    ∃ p t, TypedElectionWritten active call p ∧ p.decision = .kept actual ∧
      checkJoint active call (actualBundle p t) = true ∧
      readyOn (actualDecision p t) = some (p,.string C656OrdinaryReady.dictionary) := by
  obtain ⟨p,t,w,inputs,chosen,_,old⟩ := C656OrdinaryReady.actual_ordinary_ready656
  have old' : runFinalView655 active call = some (actualDecision p t) := old
  have same : p.inputs.source = activeInput := by
    rw [inputs]
    rfl
  have inp : ordinaryInput (actualDecision p t) = some activeInput :=
    (show ordinaryInput (actualDecision p t) = some p.inputs.source from rfl).trans (congrArg some same)
  have report : JointWritten active call (actualBundle p t) := by
    refine ⟨(final_view_exact655 _ _ _).mp old',?_⟩
    change RowExtensionWritten active call (actualDecision p t) (some (makeGraph activeInput))
    rw [RowExtensionWritten,inp]
    exact ⟨makeGraph activeInput,rfl,(make_graph_exact659 _ _ _).mp actual_corrected_graphs659.1⟩
  exact ⟨p,t,w,chosen,(checked_joint_exact659 _ _ _).mpr report,rfl⟩

theorem actual_graph_coexists_with_verified_wire659 :
    ∃ p t, TypedElectionWritten active call p ∧ p.decision = .kept actual ∧
      runFinalView655 active call = some (actualDecision p t) ∧
      GraphWritten active call (makeGraph activeInput) := by
  obtain ⟨p,t,w,_,elect,_,old⟩ := C656OrdinaryReady.actual_ordinary_ready656
  exact ⟨p,t,w,elect,old,(make_graph_exact659 _ _ _).mp actual_corrected_graphs659.1⟩

#print axioms actual_joint_ready659
#print axioms actual_graph_coexists_with_verified_wire659
end C659Actual
