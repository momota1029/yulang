import Yulang.GeneralDeclarativeI65I74G21ReplayCompiledAuthoredRows540

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire exists_exact_finite_replay)

/-- The provenance reader runs only against the original source. The
compiled observations affect the row-color calculation, not that reader. -/
def replayOriginalOnlyAuthoredRows540 (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n) {k : Nat} (cert : Wire n k) : Option Bool :=
  if checkAllUnary539 (normalAtoms537 s) then do
    let pairs ← compileAuthoredVisible540 s.current.visible
    let colors := computedUniversalRowColors539
      (normalAtoms537 (appendAuthoredRowsToOrdinary540 s pairs)) table
    replayRowAwareTable539 s pos table wires colors root cert
  else none

theorem the_original_provenance_check_alone_suffices_for_both_authored_replay_signs540
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires} {pairs : AuthoredRowPairs540}
    (compile : compileAuthoredVisible540 s.current.visible = some pairs)
    (base : EntireUnaryAtoms539 (normalAtoms537 s)) (fit : ∃ m, Fits s m)
    (original : checkRowAwareTable539 s pos table wires = true)
    (root : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replayOriginalOnlyAuthoredRows540 s pos table wires root w = some true) ↔
      SameActualWalkForEveryFit539 s table root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayOriginalOnlyAuthoredRows540 s pos table wires root w = some false) ↔
      ¬ SameActualWalkForEveryFit539 s table root) := by
  let augmented := appendAuthoredRowsToOrdinary540 s pairs
  have frame : RowFactoredOriginal539 augmented :=
    all_generated_authored_edges_are_unary_and_keep_the_old_atom_prefix540 s pairs base
  have lift : RealizesUnarySeparator539 augmented :=
    any_old_fit_supplies_the_full_row_separator_when_the_source_frame_factorizes539 frame
      ((an_old_fitting_model_exists_exactly_when_the_compiled_ordinary_source_has_one540 compile).mp fit)
  have kinds := authentic_row_aware_topology_preserves_every_child_kind539 original
  have closed : ∀ i, commonRowGraph539 augmented table i ≠ .unresolved := by
    intro i
    cases found : (table i).label <;> simp [commonRowGraph539,rowAwareGraph539,found]
  have exactReplay := exists_exact_finite_replay closed root
  have exactMeaning := (all_fit_quotient_return_exactly_means_one_actual_walk_for_all_old_fits539
      kinds lift root).trans
    (a_single_actual_return_for_every_fit_survives_exact_authored_compilation_both_ways540 compile table root)
  have check := (unary_guard_accepts_exactly_complete_input_shape539 _).mpr base
  simpa [replayOriginalOnlyAuthoredRows540,replayRowAwareTable539,compile,check,original,
    commonRowGraph539,augmented] using
    And.intro (exactReplay.1.trans exactMeaning) (exactReplay.2.trans (not_congr exactMeaning))

theorem original_only_authored_negative_replay_builds_a_refuting_fit_without_a_transformed_reader540
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires} {pairs : AuthoredRowPairs540}
    (compile : compileAuthoredVisible540 s.current.visible = some pairs)
    (base : EntireUnaryAtoms539 (normalAtoms537 s)) {before : Model} (fit : Fits s before)
    (original : checkRowAwareTable539 s pos table wires = true)
    (root : Fin n)
    (negative : ∃ (k : Nat) (w : Wire n k), replayOriginalOnlyAuthoredRows540 s pos table wires root w = some false) :
    Fits s (authoredSeparatingModel540 s pairs before) ∧
      ∀ colors, ¬ ReturnsInInterpretedRows539 table colors
        (RowsOfOldModel539 (authoredSeparatingModel540 s pairs before)) root := by
  let aug := appendAuthoredRowsToOrdinary540 s pairs
  let sep := separatorModelOnFactoredSource539 aug before
  have frame : RowFactoredOriginal539 aug :=
    all_generated_authored_edges_are_unary_and_keep_the_old_atom_prefix540 s pairs base
  have old := visible_compilation_preserves_assignment_and_native_origins_forward540 compile fit
  have fitting : Fits aug sep :=
    any_pure_row_solution_replaces_the_rows_of_an_old_fit_in_the_checked_frame539 frame old _
      (one_row_assignment_simultaneously_realizes_every_nonforced_origin539 (normalAtoms537 aug))
  have real : RealizesUnarySeparator539 aug := ⟨sep,fitting,rfl⟩
  have noUniform := (the_original_provenance_check_alone_suffices_for_both_authored_replay_signs540
    compile base ⟨before,fit⟩ original root).2.mp negative
  refine ⟨(visible_compilation_constructs_the_original_authored_values_back_without_changing_rows540
    compile fitting).1,?_⟩
  intro colors actual
  have proper : ReturnsInInterpretedRows539 table (computedUniversalRowColors539 (normalAtoms537 aug) table)
      (RowsOfOldModel539 sep) root :=
    (existence_of_an_actual_interpreted_return_does_not_depend_on_numeric_row_colors540 table colors _ _ root).mp actual
  have kinds := authentic_row_aware_topology_preserves_every_child_kind539 original
  have exactColors := computed_universal_row_classes_are_exact_in_the_separating_assignment539 (normalAtoms537 aug) table
  have got := (when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
    kinds exactColors root).mpr proper
  have all := (all_fit_quotient_return_exactly_means_one_actual_walk_for_all_old_fits539 kinds real root).mp got
  exact noUniform
    ((a_single_actual_return_for_every_fit_survives_exact_authored_compilation_both_ways540 compile table root).mp all)

end Yulang.G21OriginalKind535
