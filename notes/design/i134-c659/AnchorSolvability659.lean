import CombinedModel659
import LeastRows659

open C659
open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C659

abbrev ValueEq659 := RegularInferenceModel.Equivalent (Row := Unit) (fun _ _ => True)

def receiverAnchor659 (p : ScopedTypedWhere654) (d : ReadyWhereDict654)
    (read : FileSite → Shape → RegularVal635) : RegularVal635 :=
  read d.valuePair.receiver (shapeAtRead p.prelude.graph p.inputs.source.argument.call.receiver)

def demandAnchor659 (d : ReadyWhereDict654) (read : FileSite → Pat → RegularVal635) : RegularVal635 :=
  read d.valuePair.pattern d.selected.head.head.first

def anchoredValue659 (a b : RegularVal635) (k : ValueKey654) : RegularVal635 :=
  match k.role with
  | .actual | .actualAnchor => a
  | .demand | .demandAnchor => b

/-- Anchor agreement is necessary and sufficient; an observed ready
dictionary does not prove arbitrary interpretations agree. This is
about regular semantic values at the two checked ordinary windows. -/
theorem value_anchor_solvability659 (p : ScopedTypedWhere654) (d : ReadyWhereDict654)
    (readVal : FileSite → Shape → RegularVal635) (readPat : FileSite → Pat → RegularVal635) :
    (∃ v u, WrittenValueVal654 d.valuePair v u ∧
      WrittenInterpretations654 p d v readVal readPat ∧
      InterpretedOriginalValues654 p d v readVal readPat) ↔
    ValueEq659 (receiverAnchor659 p d readVal) (demandAnchor659 d readPat) := by
  constructor
  · rintro ⟨v,u,_,_,h⟩
    obtain ⟨cmp,src,dst⟩ := h
    exact RegularInferenceModel.equivalent_trans (RegularInferenceModel.equivalent_symm src)
      (RegularInferenceModel.equivalent_trans cmp dst)
  · intro equal
    let v := anchoredValue659 (receiverAnchor659 p d readVal) (demandAnchor659 d readPat)
    obtain ⟨u,matchVal⟩ := every_source_value_assignment d.valuePair v
    exact ⟨v,u,matchVal,⟨rfl,rfl⟩,equal,RegularInferenceModel.equivalent_refl _ _,
      RegularInferenceModel.equivalent_refl _ _⟩

/-- Fixing the actual row and the two interpretations splits
satisfiability into two independently authored conditions; there
is no residual equation equating the value and row positions. -/
theorem checked_joint_fixed_input_solvability659 {files : List OriginalFile}
    {q : OriginalOccurrence} {jr : JointReport} {p : ScopedTypedWhere654}
    {d : ReadyWhereDict654} (checked : checkJoint files q jr = true)
    (ready : readyOn jr.decision = some (p,d)) (actual : RowSet)
    (readVal : FileSite → Shape → RegularVal635) (readPat : FileSite → Pat → RegularVal635) :
    ∃ g, jr.rows = some g ∧
      ((∃ v u rows, WrittenValueVal654 d.valuePair v u ∧
        WrittenInterpretations654 p d v readVal readPat ∧
        rows (argumentKey p.inputs.source) = actual ∧
        (solveWrittenInputs d.valueProblem).Models (fun _ _ => True) u ∧
        rows (seedKey p.inputs.source) = p.inputs.source.argument.body.seed ∧
        GlobalModel g.flows rows) ↔
       (ValueEq659 (receiverAnchor659 p d readVal) (demandAnchor659 d readPat) ∧
        subRow p.inputs.source.argument.body.seed actual)) := by
  obtain ⟨g,w,exactModel⟩ := verified_joint_interpreted_models659 checked ready
  refine ⟨g,w,?_⟩
  constructor
  · rintro ⟨v,u,rows,coords,meaning,hactual,model,seed,flow⟩
    have h := (exactModel v u rows readVal readPat coords meaning).mpr ⟨model,seed,flow⟩
    refine ⟨(value_anchor_solvability659 p d readVal readPat).mp ⟨v,u,coords,meaning,h.1⟩,?_⟩
    obtain ⟨_,lower,ident⟩ := h.2.1
    change rows (argumentKey p.inputs.source) = rows (sourceKey p.inputs.source) at ident
    change subRow p.inputs.source.argument.body.seed (rows (sourceKey p.inputs.source)) at lower
    rw [← ident,hactual] at lower
    exact lower
  · rintro ⟨equal,contains⟩
    obtain ⟨v,u,coords,meaning,h⟩ := (value_anchor_solvability659 p d readVal readPat).mpr equal
    let rows := leastExtension p.inputs.source actual
    have solver := (exactModel v u rows readVal readPat coords meaning).mp
      ⟨h,least_extension_is_source_model659 _ _ contains⟩
    exact ⟨v,u,rows,coords,meaning,least_argument_eq _ _,solver⟩

#print axioms value_anchor_solvability659
#print axioms checked_joint_fixed_input_solvability659
end C659
