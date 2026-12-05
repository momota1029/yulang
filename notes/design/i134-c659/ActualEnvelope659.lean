import LeastRows659
import DecisionJoin659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C659

/-- Project the entire interpreted row graph onto the actual argument.
Only the authored effect seed constrains this projection. In particular,
a candidate, a unique role, and a ready body are not extra requirements
on the incoming row once the source packet has been admitted. -/
theorem original_actual_envelope_exact659 (p : InputRead) (actual : RowSet) :
    subRow p.argument.body.seed actual ↔
    ∃ rows, rows (seedKey p) = p.argument.body.seed ∧
      GlobalModel (rosterFlows p) rows ∧ rows (argumentKey p) = actual := by
  constructor
  · intro lower
    obtain ⟨seed,flows⟩ := (roster_model_exact p _).mp
      (least_extension_is_source_model659 p actual lower)
    exact ⟨leastExtension p actual,seed,flows,least_argument_eq p actual⟩
  · rintro ⟨rows,seed,model,actualRead⟩
    have orig := (roster_model_exact p rows).mpr ⟨seed,model⟩
    obtain ⟨⟨_,lower,copy⟩,_⟩ := orig
    have value : rows (sourceKey p) = actual := copy.symm.trans actualRead
    exact value ▸ lower

/-- The exact actual-row envelope applies to a checked joint result
irrespective of the old election's status. It is attached only when
the previous result genuinely read the original row input. -/
theorem checked_joint_actual_envelope_exact659 {files : List OriginalFile}
    {q : OriginalOccurrence} {jr : JointReport} {p : InputRead}
    (checked : checkJoint files q jr = true) (observed : ordinaryInput jr.decision = some p) :
    ∃ g, jr.rows = some g ∧
      ∀ actual, subRow p.argument.body.seed actual ↔
        ∃ rows : GlobalRows, rows (seedKey p) = p.argument.body.seed ∧
          GlobalModel g.flows rows ∧ rows (argumentKey p) = actual := by
  obtain ⟨old,extension⟩ := (checked_joint_exact659 _ _ _).mp checked
  have ingress := ordinary_input_is_original659 old observed
  have attached : ∃ g, jr.rows = some g ∧ GraphWritten files q g := by
    simpa [RowExtensionWritten,observed] using extension
  obtain ⟨g,equals,phys⟩ := attached
  have same := (independent_graph_is_unique659 ingress g).mp phys
  subst g
  refine ⟨makeGraph p,equals,?_⟩
  rw [shared_graph_preserves_order659]
  exact original_actual_envelope_exact659 p

#print axioms original_actual_envelope_exact659
#print axioms checked_joint_actual_envelope_exact659
end C659
