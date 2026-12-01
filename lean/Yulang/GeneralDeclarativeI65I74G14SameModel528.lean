import Yulang.GeneralDeclarativeI65I74G14ExactTape528

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open RetainedFull445 (FullProblem)
open CommonNominalFullCarrier (Equivalent mask)

theorem observed_required_optional_and_residual_values_exist_without_a_literal_center_read528
    (p : FullProblem) {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {i}
    (o : OriginalProjection528 f i) (m : Model) (fit : FitsFull p.state m) :
    ∃ v, readActualProjection528 o.wire m = some v ∧ BoundAtOriginalEndpoints528 o m v := by
  have meaning := EndpointHead423.source_endpoints_have_projected_meaning423 o.observed m fit.1
  cases lane : o.lane with
  | required =>
    obtain ⟨v,actual,between⟩ := meaning.required
    exact ⟨v,by simpa [readActualProjection528,OriginalProjection528.wire,lane,ProjectionLane528.hidden] using actual,
      by simpa [BoundAtOriginalEndpoints528,lane] using between⟩
  | optional =>
    obtain ⟨v,actual,between⟩ := meaning.optional
    exact ⟨v,by simpa [readActualProjection528,OriginalProjection528.wire,lane,ProjectionLane528.hidden] using actual,
      by simpa [BoundAtOriginalEndpoints528,lane] using between⟩
  | residual =>
    let v := mask [o.label] (m.assignment p.old.root.demand.arguments[o.argumentOrdinal].center).1
    exact ⟨v,by simp [v,readActualProjection528,OriginalProjection528.wire,lane,ProjectionLane528.hidden],
      by simpa [v,BoundAtOriginalEndpoints528,lane] using meaning.residual⟩

theorem the_full_state_after_exact_projection_writes_retains_old_constraints_and_the_real_targets528
    (p : FullProblem) {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (sources : ∀ i : Fin p.old.root.demand.outputs.length, OriginalProjection528 f i)
    {rows : List ProjectionWire528} (source : ExactProjectionTape528 sources rows) (m : Model) :
    FitsWithProjections528 p rows m ↔
      FitsFull p.state m ∧ ∀ i, ∃ v,
        readActualProjection528 (sources i).wire m = some v ∧
        BoundAtOriginalEndpoints528 (sources i) m v ∧
        Equivalent (m.assignment p.old.root.demand.outputs[i].target).1 v := by
  change rows = List.ofFn (fun i => (sources i).wire) at source
  subst rows
  constructor
  · intro h
    refine ⟨h.1,fun i => ?_⟩
    have row := h.2 (sources i).wire (List.mem_ofFn.mpr ⟨i,rfl⟩)
    obtain ⟨a,ra,fit⟩ := row
    obtain ⟨b,rb,bounds⟩ := observed_required_optional_and_residual_values_exist_without_a_literal_center_read528
      p (sources i) m h.1
    have same : a = b := Option.some.inj (ra.symm.trans rb)
    subst b
    exact ⟨a,ra,bounds,fit⟩
  · rintro ⟨old,every⟩
    refine ⟨old,?_⟩
    intro w found
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp found
    obtain ⟨v,source,_,fixed⟩ := every i
    exact ⟨v,source,fixed⟩

theorem fixed_G14_goal_for_original_endpoint_observations528 : G14Goal := by
  intro _ p ledger read gate seat f winner sources
  let rows := produceProjectionTape528 sources
  exact ⟨rows,checkProjectionTape528 sources,rfl,
    checker_reflects_exact_original_occurrence_mask_channel_and_target_tape528 sources,
    (fun m h i => observed_required_optional_and_residual_values_exist_without_a_literal_center_read528 p (sources i) m h),
    the_full_state_after_exact_projection_writes_retains_old_constraints_and_the_real_targets528 p sources rfl⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
