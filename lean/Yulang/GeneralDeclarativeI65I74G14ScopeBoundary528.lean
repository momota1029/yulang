import Yulang.GeneralDeclarativeI65I74G14SameModel528
import Yulang.GeneralDeclarativeI65I74G13Goal527

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open RetainedFull445 (FullProblem)

theorem a_real_G14_record_at_an_actual_argument_is_not_an_all_variable_G13_head528
    {s : GeneralDeclarativeI65.State} {q : Request} {f : AuthoredBodyFrame393 s q}
    {i : Fin q.demand.outputs.length} (source : OriginalProjection528 f i)
    (r : RepeatedRow403 q f.decl) : False := by
  have present := source.patternAt
  rw [r.literal,List.getElem?_map] at present
  cases h : r.binders[source.argumentOrdinal.val]? with
  | none => simp [h] at present
  | some n => simp [h] at present

theorem equal_projection_wires_from_one_original_request_have_equal_output_ordinals528
    {s : GeneralDeclarativeI65.State} {q : Request} {f : AuthoredBodyFrame393 s q}
    (sources : ∀ j : Fin q.demand.outputs.length, OriginalProjection528 f j)
    {i j : Fin q.demand.outputs.length}
    (same : (sources i).wire = (sources j).wire) : i = j :=
  Fin.ext (congrArg ProjectionWire528.outputOrdinal same)

theorem an_empty_original_output_list_produces_no_projection_or_new_model_obligation528
    (p : FullProblem) {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (noOutputs : p.old.root.demand.outputs = [])
    (sources : ∀ i : Fin p.old.root.demand.outputs.length, OriginalProjection528 f i) :
    produceProjectionTape528 sources = [] ∧
      ∀ m, FitsWithProjections528 p (produceProjectionTape528 sources) m ↔ FitsFull p.state m := by
  have lengthZero : p.old.root.demand.outputs.length = 0 := by simp [noOutputs]
  have empty : produceProjectionTape528 sources = [] := by
    apply List.length_eq_zero_iff.mp
    simpa [produceProjectionTape528] using lengthZero
  exact ⟨empty, by intro m; simp [empty,FitsWithProjections528]⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
