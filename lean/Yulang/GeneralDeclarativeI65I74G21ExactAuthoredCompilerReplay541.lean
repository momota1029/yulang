import Yulang.GeneralDeclarativeI65I74G21ExactAuthoredTransport541
import Yulang.GeneralDeclarativeI65I74G21ReplayOriginalOnlyAuthored540

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open CommonRoleRegularGraph (successors)
open Yulang.QuotientObservation471 (Wire exists_exact_finite_replay)

abbrev AuthoredReader541 := List AuthoredNominal → Option AuthoredRowPairs540

/-- Only simulated row colors use the additional constraints. The source
reader continues to consume only the original typed declarations and atoms. -/
def replayExactAuthoredCompiler541 (reader : AuthoredReader541)
    (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n) {k : Nat} (cert : Wire n k) : Option Bool :=
  if checkAllUnary539 (normalAtoms537 s) then do
    let ps ← reader s.current.visible
    replayRowAwareTable539 s pos table wires
      (computedUniversalRowColors539 (normalAtoms537 (appendAuthoredRowsToOrdinary540 s ps)) table) root cert
  else none

theorem any_exact_authored_compilation_preserves_the_original_uniform_walk541
    {s : State} {ps : AuthoredRowPairs540} (sound : ExactAuthoredCompilation541 s ps)
    (table : RowAwareTable539 n) (root : Fin n) :
    SameActualWalkForEveryFit539 (appendAuthoredRowsToOrdinary540 s ps) table root ↔
      SameActualWalkForEveryFit539 s table root := by
  have next : successors (commonRowGraph539 (appendAuthoredRowsToOrdinary540 s ps) table) =
      successors (commonRowGraph539 s table) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table _ _)
  unfold SameActualWalkForEveryFit539
  rw [next]
  constructor
  · rintro ⟨child,edge,last,walk,all⟩
    exact ⟨child,edge,last,walk,fun m f =>
      all m (an_exact_authored_compilation_preserves_the_entire_old_assignment_forward541 sound f)⟩
  · rintro ⟨child,edge,last,walk,all⟩
    refine ⟨child,edge,last,walk,fun m f => ?_⟩
    exact all (restoreOriginalAuthoredViews540 s m)
      (every_fit_of_an_exact_authored_compilation_can_restore_original_views_and_native_syntax541 sound f).1

theorem each_replay_sign_is_exact_for_any_sound_authored_compiler_using_only_original_provenance541
    {reader : AuthoredReader541} {s : State} {pos : Positions p}
    {table : RowAwareTable539 n} {wires} {ps : AuthoredRowPairs540}
    (compiled : reader s.current.visible = some ps) (sound : ExactAuthoredCompilation541 s ps)
    (base : EntireUnaryAtoms539 (normalAtoms537 s)) (fits : ∃ m, Fits s m)
    (original : checkRowAwareTable539 s pos table wires = true) (root : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replayExactAuthoredCompiler541 reader s pos table wires root w = some true) ↔
      SameActualWalkForEveryFit539 s table root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayExactAuthoredCompiler541 reader s pos table wires root w = some false) ↔
      ¬ SameActualWalkForEveryFit539 s table root) := by
  let aug := appendAuthoredRowsToOrdinary540 s ps
  have frame : RowFactoredOriginal539 aug :=
    all_generated_authored_edges_are_unary_and_keep_the_old_atom_prefix540 s ps base
  have lift : RealizesUnarySeparator539 aug :=
    any_old_fit_supplies_the_full_row_separator_when_the_source_frame_factorizes539 frame
      ((exact_authored_compilation_has_an_old_model_iff_the_original_source_does541 sound).mpr fits)
  have kinds := authentic_row_aware_topology_preserves_every_child_kind539 original
  have closed : ∀ i, commonRowGraph539 aug table i ≠ .unresolved := by
    intro i
    cases h : (table i).label <;> simp [commonRowGraph539,rowAwareGraph539,h]
  have exact := exists_exact_finite_replay closed root
  have interpret := (all_fit_quotient_return_exactly_means_one_actual_walk_for_all_old_fits539
      kinds lift root).trans (any_exact_authored_compilation_preserves_the_original_uniform_walk541 sound table root)
  have guard := (unary_guard_accepts_exactly_complete_input_shape539 _).mpr base
  simpa [replayExactAuthoredCompiler541,replayRowAwareTable539,guard,compiled,original,commonRowGraph539,aug] using
    And.intro (exact.1.trans interpret) (exact.2.trans (not_congr interpret))

theorem an_unsupported_authored_compilation_produces_no_source_replay_sign541
    (reader : AuthoredReader541) (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n)
    (unknown : reader s.current.visible = none) {k : Nat} (w : Wire n k) :
    replayExactAuthoredCompiler541 reader s pos table wires root w = none := by
  cases h : checkAllUnary539 (normalAtoms537 s) <;> simp [replayExactAuthoredCompiler541,h,unknown]

end Yulang.G21OriginalKind535
