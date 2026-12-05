import AnchorSolvability659
import ActualReceipt659

open Yulang
open C659 C657Receipt
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659Actual
set_option maxRecDepth 21000
set_option maxHeartbeats 24000000

def ordinaryDictionary659 : ReadyWhereDict654 := .string C656OrdinaryReady.dictionary

def pinnedJointModels659 (p : ScopedTypedWhere654) (actualRow : RowSet)
    (src : FileSite → Shape → RegularVal635) (target : FileSite → Pat → RegularVal635) : Prop :=
  let d := ordinaryDictionary659
  ∃ v u rows, WrittenValueVal654 d.valuePair v u ∧
    WrittenInterpretations654 p d v src target ∧
    rows (argumentKey p.inputs.source) = actualRow ∧
    (solveWrittenInputs d.valueProblem).Models (fun _ _ => True) u ∧
    rows (seedKey p.inputs.source) = p.inputs.source.argument.body.seed ∧
    GlobalModel (makeGraph activeInput).flows rows

/-- On the bytes of the actual kept original call (not a fabricated
candidate), a model with pinned ordinary anchors exists exactly when
they agree and the actual row includes E. The proof does not assign
the authored first-position interpretation on the user's behalf. -/
theorem original_E_and_anchor_exact659 :
    ∃ p t, checkJoint active call (actualBundle p t) = true ∧
      p.decision = .kept actual ∧
      ∀ (actualRow : RowSet) (src : FileSite → Shape → RegularVal635)
        (target : FileSite → Pat → RegularVal635),
        pinnedJointModels659 p actualRow src target ↔
          ValueEq659 (receiverAnchor659 p ordinaryDictionary659 src)
            (demandAnchor659 ordinaryDictionary659 target) ∧ actualRow "E" := by
  obtain ⟨p,t,w,inputs,elect,_,old⟩ := C656OrdinaryReady.actual_ordinary_ready656
  have same : p.inputs.source = activeInput := by rw [inputs]; rfl
  have old' : runFinalView655 active call = some (actualDecision p t) := old
  have inp : ordinaryInput (actualDecision p t) = some activeInput :=
    (show ordinaryInput (actualDecision p t) = some p.inputs.source from rfl).trans (congrArg some same)
  have report : JointWritten active call (actualBundle p t) := by
    refine ⟨(final_view_exact655 _ _ _).mp old',?_⟩
    change RowExtensionWritten active call (actualDecision p t) (some (makeGraph activeInput))
    rw [RowExtensionWritten,inp]
    exact ⟨makeGraph activeInput,rfl,(make_graph_exact659 _ _ _).mp actual_corrected_graphs659.1⟩
  have checked := (checked_joint_exact659 _ _ _).mpr report
  refine ⟨p,t,checked,elect,?_⟩
  intro actualRow src target
  have ready : readyOn (actualBundle p t).decision = some (p,ordinaryDictionary659) := rfl
  obtain ⟨g,eq,solves⟩ := checked_joint_fixed_input_solvability659 checked ready actualRow src target
  have graph : makeGraph activeInput = g := Option.some.inj eq
  subst g
  have lower : p.inputs.source.argument.body.lower = ["E"] := by rw [same]; rfl
  have conditions : subRow p.inputs.source.argument.body.seed actualRow ↔ actualRow "E" := by
    simp [subRow,BodyRow.seed,lower]
  change pinnedJointModels659 p actualRow src target ↔ _
  unfold pinnedJointModels659
  exact solves.trans (and_congr_right fun _ => conditions)

#print axioms original_E_and_anchor_exact659
end C659Actual
