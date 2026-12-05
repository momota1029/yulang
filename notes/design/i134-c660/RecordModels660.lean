import ReadyDomain660
import AnchorSolvability659

open C659 C660
open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C660
set_option maxRecDepth 9500

def acceptedSourceView (p : ScopedTypedWhere654) (d : ReadyWhereDict654)
    (site : FileSite) (v : Shape) : Val :=
  if site = d.valuePair.receiver then (sourceRecordView p.prelude.graph v).getD .bottom else .bottom

def acceptedDemandView (p : ScopedTypedWhere654) (d : ReadyWhereDict654)
    (site : FileSite) (v : Pat) : Val :=
  if site = d.valuePair.pattern ∧ v = d.selected.head.head.first then
    (demandRecordView p.prelude.graph
      (shapeAtRead p.prelude.graph p.inputs.source.argument.call.receiver) d.selected.head).getD .bottom
  else .bottom

/-- The generated record anchor solves the ordinary side for the whole
checked single-record/capture subfragment. The normal-mode report and
the shape of the two original positions suffice; even the equality of
the field labels is recovered, not supplied. The actual row is pinned
independently and only its authored lower set constrains existence. -/
theorem checked_record_model_exists_exactly_above_seed660
    {files : List OriginalFile} {q : OriginalOccurrence} {j : JointReport}
    {p : ScopedTypedWhere654} {d : ReadyWhereDict654}
    (checked : checkJoint files q j = true) (ready : readyOn j.decision = some (p,d))
    {label field callee arg binder : String}
    (argAt : p.inputs.source.argument.call.receiver = .record label callee arg)
    (headAt : d.selected.head.head.first = .record field (.var binder)) :
    ∃ g, j.rows = some g ∧ field = label ∧
      receiverAnchor659 p d (acceptedSourceView p d) = regularRecord label p.prelude.graph ∧
      demandAnchor659 d (acceptedDemandView p d) = regularRecord label p.prelude.graph ∧
      ∀ actual : RowSet,
        (∃ v u r, WrittenValueVal654 d.valuePair v u ∧
          WrittenInterpretations654 p d v (acceptedSourceView p d) (acceptedDemandView p d) ∧
          r (argumentKey p.inputs.source) = actual ∧
          (solveWrittenInputs d.valueProblem).Models (fun _ _ => True) u ∧
          r (seedKey p.inputs.source) = p.inputs.source.argument.body.seed ∧
          GlobalModel g.flows r) ↔ subRow p.inputs.source.argument.body.seed actual := by
  obtain ⟨same,shape⟩ := ready_record_field_comes_from_original_match660 checked ready argAt headAt
  have demand := (demand_record_view_exact660 _ _ _ _).mpr shape
  have source := the_two_generated_views_agree660 demand
  have a : receiverAnchor659 p d (acceptedSourceView p d) = regularRecord label p.prelude.graph := by
    simp [receiverAnchor659,acceptedSourceView,source]
  have b : demandAnchor659 d (acceptedDemandView p d) = regularRecord label p.prelude.graph := by
    simp [demandAnchor659,acceptedDemandView,demand]
  obtain ⟨g,rows,_⟩ :=
    verified_joint_interpreted_models659 checked ready
  refine ⟨g,rows,same,a,b,?_⟩
  intro actual
  obtain ⟨g',rows',exactAt⟩ :=
    checked_joint_fixed_input_solvability659 checked ready actual
      (acceptedSourceView p d) (acceptedDemandView p d)
  have ident := Option.some.inj (rows.symm.trans rows')
  subst g'
  exact exactAt.trans (by rw [a,b]; exact and_iff_right (RegularInferenceModel.equivalent_refl _ _))

#print axioms checked_record_model_exists_exactly_above_seed660
end C660
