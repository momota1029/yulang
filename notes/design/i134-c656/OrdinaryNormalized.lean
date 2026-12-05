import ProducePacket

open C656ProducePacket
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

namespace C656OrdinaryNormalized

set_option maxRecDepth 42000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def source : Source := {src with consumer := ⟨"b","j","a","v"⟩}

theorem projection : projectionAt source = some pick := chosen_projection

theorem rec_use : I121.checkRecUse (recView source) = true := by cbv

private def normalized : Option (GroundRelease × I121.FreshRead × I121.FreshGraph) := do
  let g ← produce source pick
  let r ← Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.read source g
  let n ← fresh source r
  return (g,r,n)

private theorem normalized_evaluates : normalized.isSome = true := by cbv

theorem actual_solver_pipeline :
    ∃ g r n, produce source pick = some g ∧
      Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.read source g = some r ∧
      fresh source r = some n := by
  cases x : normalized with
  | none =>
    have distinct := normalized_evaluates
    simp [x] at distinct
  | some p =>
    unfold normalized at x
    obtain ⟨g,produced,rest⟩ := Option.bind_eq_some_iff.mp x
    obtain ⟨r,read,more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨n,freshened,_⟩ := Option.bind_eq_some_iff.mp more
    exact ⟨g,r,n,produced,read,freshened⟩

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

private def matchingObservedReceiver (data : GroundRelease × I121.FreshRead × I121.FreshGraph) : Bool :=
  decide (renumberReceiver data.2.2.actualItem (.record "n" (.cycle 13)) =
    shapeAtRead data.2.2 (.record "n" "j" "a"))

private theorem graph_matches_observed_receiver :
    normalized.any matchingObservedReceiver = true := by cbv

theorem actual_solver_with_matching_receiver :
    ∃ g r n, produce source pick = some g ∧
      Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.read source g = some r ∧
      fresh source r = some n ∧
      renumberReceiver n.actualItem (.record "n" (.cycle 13)) =
        shapeAtRead n (.record "n" "j" "a") := by
  cases x : normalized with
  | none =>
    have distinct := graph_matches_observed_receiver
    simp [x] at distinct
  | some p =>
    have observed : matchingObservedReceiver p = true := by
      simpa [x] using graph_matches_observed_receiver
    unfold normalized at x
    obtain ⟨g,produced,rest⟩ := Option.bind_eq_some_iff.mp x
    obtain ⟨r,read,more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨n,freshened,eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    exact ⟨g,r,n,produced,read,freshened,of_decide_eq_true observed⟩

#print axioms actual_solver_pipeline
#print axioms actual_solver_with_matching_receiver

end C656OrdinaryNormalized
