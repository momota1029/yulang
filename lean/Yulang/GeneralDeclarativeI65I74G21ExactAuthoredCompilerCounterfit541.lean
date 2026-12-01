import Yulang.GeneralDeclarativeI65I74G21ExactAuthoredCompilerReplay541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire)

theorem any_sound_authored_compiler_negative_constructs_a_concrete_original_counterfit541
    {reader : AuthoredReader541} {s : State} {pos : Positions p}
    {table : RowAwareTable539 n} {wires} {ps : AuthoredRowPairs540}
    (compiled : reader s.current.visible = some ps) (sound : ExactAuthoredCompilation541 s ps)
    (base : EntireUnaryAtoms539 (normalAtoms537 s)) {before : Model} (fit : Fits s before)
    (original : checkRowAwareTable539 s pos table wires = true) (root : Fin n)
    (neg : ∃ (k : Nat) (w : Wire n k),
      replayExactAuthoredCompiler541 reader s pos table wires root w = some false) :
    Fits s (authoredSeparatingModel540 s ps before) ∧
      ∀ colors, ¬ ReturnsInInterpretedRows539 table colors
        (RowsOfOldModel539 (authoredSeparatingModel540 s ps before)) root := by
  let aug := appendAuthoredRowsToOrdinary540 s ps
  let sep := separatorModelOnFactoredSource539 aug before
  have frame : RowFactoredOriginal539 aug :=
    all_generated_authored_edges_are_unary_and_keep_the_old_atom_prefix540 s ps base
  have seed := an_exact_authored_compilation_preserves_the_entire_old_assignment_forward541 sound fit
  have valid : Fits aug sep :=
    any_pure_row_solution_replaces_the_rows_of_an_old_fit_in_the_checked_frame539 frame seed _
      (one_row_assignment_simultaneously_realizes_every_nonforced_origin539 (normalAtoms537 aug))
  have exactSep : RealizesUnarySeparator539 aug := ⟨sep,valid,rfl⟩
  have no := (each_replay_sign_is_exact_for_any_sound_authored_compiler_using_only_original_provenance541
    compiled sound base ⟨before,fit⟩ original root).2.mp neg
  refine ⟨(every_fit_of_an_exact_authored_compilation_can_restore_original_views_and_native_syntax541 sound valid).1,?_⟩
  intro colors h
  have actual : ReturnsInInterpretedRows539 table (computedUniversalRowColors539 (normalAtoms537 aug) table)
      (RowsOfOldModel539 sep) root :=
    (existence_of_an_actual_interpreted_return_does_not_depend_on_numeric_row_colors540 table colors _ _ root).mp h
  have kinds := authentic_row_aware_topology_preserves_every_child_kind539 original
  have color := computed_universal_row_classes_are_exact_in_the_separating_assignment539 (normalAtoms537 aug) table
  have graph := (when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
    kinds color root).mpr actual
  have uniform := (all_fit_quotient_return_exactly_means_one_actual_walk_for_all_old_fits539 kinds exactSep root).mp graph
  exact no ((any_exact_authored_compilation_preserves_the_original_uniform_walk541 sound table root).mp uniform)

theorem any_two_exact_author_compilations_agree_on_the_existence_of_both_original_replay_signs541
    {r₁ r₂ : AuthoredReader541} {s : State} {pos : Positions p}
    {table : RowAwareTable539 n} {wires} {ps₁ ps₂ : AuthoredRowPairs540}
    (c₁ : r₁ s.current.visible = some ps₁) (e₁ : ExactAuthoredCompilation541 s ps₁)
    (c₂ : r₂ s.current.visible = some ps₂) (e₂ : ExactAuthoredCompilation541 s ps₂)
    (base : EntireUnaryAtoms539 (normalAtoms537 s)) (fits : ∃ m, Fits s m)
    (original : checkRowAwareTable539 s pos table wires = true) (root : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replayExactAuthoredCompiler541 r₁ s pos table wires root w = some true) ↔
      ∃ (k : Nat) (w : Wire n k), replayExactAuthoredCompiler541 r₂ s pos table wires root w = some true) ∧
    ((∃ (k : Nat) (w : Wire n k), replayExactAuthoredCompiler541 r₁ s pos table wires root w = some false) ↔
      ∃ (k : Nat) (w : Wire n k), replayExactAuthoredCompiler541 r₂ s pos table wires root w = some false) := by
  have a := each_replay_sign_is_exact_for_any_sound_authored_compiler_using_only_original_provenance541 c₁ e₁ base fits original root
  have b := each_replay_sign_is_exact_for_any_sound_authored_compiler_using_only_original_provenance541 c₂ e₂ base fits original root
  exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

end Yulang.G21OriginalKind535
