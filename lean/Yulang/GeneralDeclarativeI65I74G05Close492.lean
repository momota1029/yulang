import Yulang.GeneralDeclarativeI65I74G05CoordinateDispatch488

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485

/-- The fixed project goal with its original independent hypotheses.
One dispatcher supplies every clause, including the zero-argument case. -/
theorem fixed_g05_goal_holds_with_the_original_demand_scoped_dispatcher492 : G05Goal := by
  intro p gd
  refine ⟨fun n => @checkFlatWithDemandScopedG05Tag488 n p gd,?_,?_,?_⟩
  · intro n pos rel coords permit test r w
    cases coords <;> rfl
  · intro n pos rel coords permit test old updated oldWire updateWire
    cases coords <;> exact ⟨rfl,rfl⟩
  · intro n pos rel coords permit test Allowed meaning evidence scope protocol modelSound
    exact ⟨fun _ _ accept =>
        verified_g05_report_has_exact_original_coordinates_and_evidence_for_all_fitting_models488
          Allowed scope meaning protocol evidence modelSound accept,
      fun r exactReport =>
        independently_exact_g05_reports_reify_without_an_observation_order_or_arity_assumption488
          p gd pos rel coords permit test Allowed meaning scope protocol r exactReport⟩

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
