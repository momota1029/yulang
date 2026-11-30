import Yulang.GeneralDeclarativeI65I74G12SourceAtlas526
import Yulang.GeneralDeclarativeI65I74G12DefaultAddresses526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedOutput401)
open RetainedFull445 (FullProblem)
open ResidualScope508 (appendExactRows509 decodeRowWrite509)
open OriginalExplicit525 (enrichFullProblem525 PhysicalWriteMeans525 liftOutputIntoAtlas525
  enrich_atlas_cannot_shadow_an_independently_computed_typed_plan_with_a_different_plan525
  append_enriched_exact_rows_is_equivalent_to_old_fits_and_their_original_encoded_equalities525)
open WholeMerge517 (readAllOriginalOutputs518 all_named_outputs_read_back_from_their_real_frame518)

def embedAuthoredOutput526 {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (ident : f.decl.Identified)
    (i : Fin p.old.root.demand.outputs.length) (slot : AuthoredOutputSlot526 f i) :
    NamedMixedOutput401 (enrichFullProblem525 p (sourceOutputAtlas526 f)).old.state.b6 f i :=
  let out := atlasOutput526 ident i slot
  liftOutputIntoAtlas525 out
    (enrich_atlas_cannot_shadow_an_independently_computed_typed_plan_with_a_different_plan525
      p.old.state.b6 (sourceOutputAtlas526 f) out.originalTyped)

theorem authored_default_and_explicit_rows_are_exactly_the_constraints_added_after_selection526
    {p : FullProblem} (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (ident : f.decl.Identified)
    (writes : List Check408.Write) (source : ExactAuthoredOutputTape526 f writes) :
    let enriched := enrichFullProblem525 p (sourceOutputAtlas526 f)
    ∃ rows : List (RetainedEquation enriched.old.state),
      rows.map decodeRowWrite509 = writes ∧
      ∀ m : I72.Model, FitsFull (appendExactRows509 enriched rows).state m ↔
        FitsFull p.state m ∧ ∀ w ∈ writes, PhysicalWriteMeans525 m w := by
  obtain ⟨slots,rfl⟩ := source
  let enriched := enrichFullProblem525 p (sourceOutputAtlas526 f)
  let out i := embedAuthoredOutput526 (p := p) ident i (slots i)
  let rows : List (RetainedEquation enriched.old.state) := List.ofFn fun i => ⟨p.old.root,f,i,out i⟩
  have wire : rows.map decodeRowWrite509 = List.ofFn (fun i => (slots i).wire) := by
    simp only [rows,List.map_ofFn]
    rfl
  refine ⟨rows,wire,?_⟩
  intro m
  rw [←wire]
  exact append_enriched_exact_rows_is_equivalent_to_old_fits_and_their_original_encoded_equalities525
    p (sourceOutputAtlas526 f) rows m

theorem fixed_G12_goal_for_original_default_and_explicit_outputs526 : G12Goal := by
  intro _ p f id
  exact ⟨produceAuthoredOutputs526 f id,checkAuthoredOutputs526 f id,sourceOutputAtlas526 f,
    output_tape_compiler_reflects_every_original_body_at_its_original_order526 f id,
    output_tape_checker_does_not_replace_a_body_name_target_or_output_position526 f id,
    no_actual_same_name_explicit_formula_can_coexist_with_an_accepted_default526 f,
    authored_default_and_explicit_rows_are_exactly_the_constraints_added_after_selection526 f id⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
