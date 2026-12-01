import Yulang.GeneralDeclarativeI65I74G11EnrichAtlas525
import Yulang.GeneralDeclarativeI65I74G07MatchRetainedRows509

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedOutput401)
open RetainedFull445 (FullProblem)
open ResidualScope508 (decodeRowWrite509 actualWriteEquation509 appendExactRows509
  exact_physical_write_denotes_the_original_typed_row509 appending_original_target_rows_keeps_all_old_constraints509)
open CommonNominalFullCarrier (Equivalent)

def PhysicalWriteMeans525 (m : I72.Model) (w : Check408.Write) : Prop :=
  ∃ ty, actualWriteEquation509 m w = some (w.target.target,ty) ∧
    Equivalent (m.assignment w.target.target).1 ty

theorem physical_explicit_write_means_the_same_equality_as_the_original_typed_row525
    {s : I72.State} (m : I72.Model) (r : RetainedEquation s) :
    PhysicalWriteMeans525 m (decodeRowWrite509 r) ↔ r.Means m := by
  unfold PhysicalWriteMeans525 RetainedEquation.Means
  rw [exact_physical_write_denotes_the_original_typed_row509]
  rfl

theorem append_enriched_exact_rows_is_equivalent_to_old_fits_and_their_original_encoded_equalities525
    (p : FullProblem) (a : GeneralDeclarativeI65.B6OccurrenceAtlas401 p.old.state.core)
    (rows : List (RetainedEquation (enrichFullProblem525 p a).old.state)) (m : I72.Model) :
    FitsFull (appendExactRows509 (enrichFullProblem525 p a) rows).state m ↔
      FitsFull p.state m ∧ ∀ w ∈ rows.map decodeRowWrite509, PhysicalWriteMeans525 m w := by
  rw [appending_original_target_rows_keeps_all_old_constraints509,
    making_typed_output_annotations_available_does_not_change_any_fitting_model525]
  constructor
  · rintro ⟨old,every⟩
    refine ⟨old,?_⟩
    intro w seen
    obtain ⟨row,member,rfl⟩ := List.mem_map.mp seen
    exact (physical_explicit_write_means_the_same_equality_as_the_original_typed_row525 m row).mpr (every row member)
  · rintro ⟨old,every⟩
    exact ⟨old,fun r seen =>
      (physical_explicit_write_means_the_same_equality_as_the_original_typed_row525 m r).mp
        (every _ (List.mem_map_of_mem seen))⟩

def embedCompiledExplicitSlot525 {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {i : Fin p.old.root.demand.outputs.length}
    (ident : f.decl.Identified) (slot : ExplicitSyntaxSlot525 f i) :
    NamedMixedOutput401 (enrichFullProblem525 p (sourceExplicitAtlas525 f)).old.state.b6 f i :=
  let out := citeOriginalSyntax525 ident slot
  liftOutputIntoAtlas525 out (enrich_atlas_cannot_shadow_an_independently_computed_typed_plan_with_a_different_plan525
    p.state.base.b6 (sourceExplicitAtlas525 f) out.originalTyped)

theorem compiled_source_has_exact_retained_rows_without_overwriting_any_previous_constraint525
    (p : FullProblem) (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (ident : f.decl.Identified)
    (writes : List Check408.Write) (source : IndependentExplicitSource525 f writes) :
    let enriched := enrichFullProblem525 p (sourceExplicitAtlas525 f)
    ∃ rows : List (RetainedEquation enriched.old.state),
      produceExplicitRows525 (p := enriched) f ident = some rows ∧
      rows.map decodeRowWrite509 = writes ∧
      ∀ m : I72.Model, FitsFull (appendExactRows509 enriched rows).state m ↔
        FitsFull p.state m ∧ ∀ w ∈ writes, PhysicalWriteMeans525 m w := by
  obtain ⟨slots,rfl⟩ := source
  let enriched := enrichFullProblem525 p (sourceExplicitAtlas525 f)
  let out (i : Fin p.old.root.demand.outputs.length) := embedCompiledExplicitSlot525 (p := p) ident (slots i)
  let rows : List (RetainedEquation enriched.old.state) := List.ofFn fun i => ⟨p.old.root,f,i,out i⟩
  have exact : ExactExplicitRows525 (p := enriched) f rows := ⟨out,fun i => ⟨(slots i).written,rfl⟩,rfl⟩
  have encoding : rows.map decodeRowWrite509 = List.ofFn fun i => (slots i).wire := by
    simp only [rows,List.map_ofFn]
    rfl
  refine ⟨rows,(explicit_producer_has_every_original_slot_once_and_only_in_its_actual_order525
    (p := enriched) f ident rows).mpr exact,encoding,?_⟩
  intro m
  rw [←encoding]
  exact append_enriched_exact_rows_is_equivalent_to_old_fits_and_their_original_encoded_equalities525
    p (sourceExplicitAtlas525 f) rows m

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
