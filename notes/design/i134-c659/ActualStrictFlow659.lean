import ActualIngress659
import HeadSlack659

open C659 C657Receipt
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C659Actual

/-- Explicit strict witness on the actual admitted active files.
The source lower seed contains E. A different effect can inhabit the
written implementation head and binder while absent from the actual
row. This is a semantic witness, not a claim the extra effect is written. -/
theorem original_strict_covariance_witness659 :
    ∃ r : GlobalRows, GlobalModel (makeGraph activeInput).flows r ∧
      r (.argument activeArgument.argumentSite) "E" ∧
      ¬ r (.argument activeArgument.argumentSite) "Unused" ∧
      r (.head actual.headerSite) "Unused" ∧
      r (.binder actual.binderSite) "Unused" ∧
      ¬ subRow (r (.head actual.headerSite)) (r (.argument activeArgument.argumentSite)) := by
  have checked := (checked_graph_exact659 _ _ _).mpr
    ((make_graph_exact659 _ _ _).mp actual_corrected_graphs659.1)
  obtain ⟨p,ingress,witness⟩ := checked_graph_has_independent_strict_head659 checked
  have same : p = activeInput := Option.some.inj
    (((source_ingress_exact _ _ _).mpr ingress).symm.trans active_guarded)
  subst p
  have member : actual ∈ activeInput.loaded := List.mem_cons_self
  have independent : independentHead activeInput actual := by
    intro k mem notEq
    change k ∈ [actual] at mem
    exact False.elim (notEq (List.mem_singleton.mp mem))
  let seed : RowSet := activeArgument.body.seed
  have lower : activeArgument.body.lower = ["E"] := rfl
  have absent : ¬ seed "Unused" := by simp [seed,BodyRow.seed,lower]
  have carries : seed "E" := by simp [seed,BodyRow.seed,lower]
  obtain ⟨r,_,model,atArg,atHead,atBinder,strict,_⟩ :=
    witness actual member seed "Unused" (fun _ h => h) absent independent
  exact ⟨r,model,atArg.symm ▸ carries,atArg.symm ▸ absent,atHead,atBinder,strict⟩

#print axioms original_strict_covariance_witness659
end C659Actual
