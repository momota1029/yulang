import ActualIngress659
import AnchorSolvability659
import JointIntroduction659
import PureReady

open Yulang
open C659 C657Receipt
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659Actual

def pureDec659 (p : ScopedTypedWhere654) (t : ReleaseTokens654) : FinalView655 :=
  stagedOrdinaryView656 ⟨⟨.elected p,some (.string C657Pure.pureDictionary)⟩,some t⟩

/-- The real pure original keeps the same implementation but removes
the lower seed. Every actual row, including the empty row, is then
admissible when the ordinary anchors agree. Unlike the active example,
there is no forced membership of E. -/
theorem pure_original_row_and_anchor_exact659 :
    ∃ p t g,
      checkJoint pureFiles call ⟨pureDec659 p t,some g⟩ = true ∧
      p.decision = .kept actual ∧
      g = makeGraph pureInput ∧
      ∀ (actualRow : RowSet) (src : FileSite → Shape → RegularVal635)
        (target : FileSite → Pat → RegularVal635),
        let d : ReadyWhereDict654 := .string C657Pure.pureDictionary
        (∃ v u rows, WrittenValueVal654 d.valuePair v u ∧
          WrittenInterpretations654 p d v src target ∧
          rows (argumentKey p.inputs.source) = actualRow ∧
          (solveWrittenInputs d.valueProblem).Models (fun _ _ => True) u ∧
          rows (seedKey p.inputs.source) = p.inputs.source.argument.body.seed ∧
          GlobalModel g.flows rows) ↔
        ValueEq659 (receiverAnchor659 p d src) (demandAnchor659 d target) := by
  obtain ⟨p,t,_,seed,elect,_,old⟩ := C657Pure.authored_pure_ready657
  let j : JointReport := ⟨pureDec659 p t,some (makeGraph p.inputs.source)⟩
  have ready : readyOn j.decision = some (p,.string C657Pure.pureDictionary) := rfl
  have run : runJoint pureFiles call = some j := joint_from_actual_old_read659 old rfl
  have checked : checkJoint pureFiles call j = true :=
    (checked_joint_exact659 _ _ _).mpr ((joint_report_exact659 _ _ _).mp run)
  have ingress := ordinary_input_is_original659 ((final_view_exact655 _ _ _).mp old)
    (show ordinaryInput (pureDec659 p t) = some p.inputs.source from rfl)
  have same : p.inputs.source = pureInput := Option.some.inj
    (((source_ingress_exact _ _ _).mpr ingress).symm.trans pure_guarded)
  refine ⟨p,t,makeGraph p.inputs.source,checked,elect,congrArg makeGraph same,?_⟩
  intro actualRow src target
  obtain ⟨g,eq,solves⟩ := checked_joint_fixed_input_solvability659 checked ready actualRow src target
  have graph : makeGraph p.inputs.source = g := Option.some.inj eq
  subst g
  have empty : subRow p.inputs.source.argument.body.seed actualRow := by
    simp [subRow,BodyRow.seed,seed]
  exact solves.trans (and_iff_left empty)

#print axioms pure_original_row_and_anchor_exact659
end C659Actual
