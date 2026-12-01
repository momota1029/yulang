import Yulang.GeneralDeclarativeI65I74G21SelectedFullFitUnionClasses542
import Yulang.GeneralDeclarativeI65I74G21FullUnionColorContract542
import Yulang.GeneralDeclarativeI65I74G21UniformOldFitReturn539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality exists_exact_finite_replay)

def originalUnionColors542 (cs : List UnionRowConstraint541) (table : RowAwareTable539 n) : Nat → Nat :=
  unionNamedClass542 cs (knownRowNames539 table)

def replayOriginalFullUnion542 (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n) {k : Nat} (cert : Wire n k) : Option Bool := do
  let cs ← compileOriginalFullUnionFrame542 s
  replayRowAwareTable539 s pos table wires (originalUnionColors542 cs table) root cert

theorem actual_original_source_rows_realize_the_union_colors_of_every_listed_vertex542
    (s : State) (seed : Model) (cs : List UnionRowConstraint541) (table : RowAwareTable539 n) :
    ExactModelRowColors539 table
      (RowsOfOldModel539 (selectedFullUnionFit542 s seed cs (knownRowNames539 table)))
      (originalUnionColors542 cs table) := by
  intro i j a b left right
  exact selected_original_fit_realizes_every_named_class_from_the_pure_union_table542 s seed cs
    (knownRowNames539 table) (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := i) left)
    (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := j) right)

theorem exact_original_union_colors_are_sound_in_every_original_fitting_model542
    {s : State} {seed : Model} {cs : List UnionRowConstraint541}
    (compiled : compileOriginalFullUnionFrame542 s = some cs) (fit : Fits s seed)
    (table : RowAwareTable539 n) :
    ColorsSoundInEveryOriginalFit542 s table (originalUnionColors542 cs table) := by
  intro i j a b left right same
  exact (computed_union_colors_characterize_named_row_equality_in_every_original_fit542
    compiled fit (knownRowNames539 table)
    (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := i) left)
    (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := j) right)).mp same

theorem original_full_union_graph_return_is_the_same_actual_return_for_all_fits542
    {s : State} {seed : Model} {cs} {table : RowAwareTable539 n}
    (compiled : compileOriginalFullUnionFrame542 s = some cs) (fit : Fits s seed)
    (kinded : RowAwareKinds539 table) (root : Fin n) :
    ReturnsUpToEquality (rowAwareGraph539 table (originalUnionColors542 cs table)) root ↔
      SameActualWalkForEveryFit539 s table root := by
  have next : successors (rowAwareGraph539 table (originalUnionColors542 cs table)) =
      successors (commonRowGraph539 s table) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table _ _)
  have eqVertex (i j : Fin n) :=
    any_exact_realized_coloring_characterizes_all_original_fits542 kinded
      (the_finite_union_separator_rebuilds_one_actual_fitting_source_model542 compiled fit (knownRowNames539 table))
      (actual_original_source_rows_realize_the_union_colors_of_every_listed_vertex542 s seed cs table)
      (exact_original_union_colors_are_sound_in_every_original_fitting_model542 compiled fit table) i j
  unfold SameActualWalkForEveryFit539
  constructor
  · rintro ⟨child,edge,last,walk,eq⟩
    rw [next] at edge walk
    exact ⟨child,edge,last,walk,(eqVertex last root).mp eq⟩
  · rintro ⟨child,edge,last,walk,all⟩
    rw [← next] at edge walk
    exact ⟨child,edge,last,walk,(eqVertex last root).mpr all⟩

theorem original_read_only_union_replay_has_both_exact_signs_with_a_real_source_fit542
    {s : State} {seed : Model} {cs} {pos : Positions p} {table : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n}
    (compiled : compileOriginalFullUnionFrame542 s = some cs) (fit : Fits s seed)
    (original : checkRowAwareTable539 s pos table wires = true) (root : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replayOriginalFullUnion542 s pos table wires root w = some true) ↔
      SameActualWalkForEveryFit539 s table root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayOriginalFullUnion542 s pos table wires root w = some false) ↔
      ¬ SameActualWalkForEveryFit539 s table root) := by
  have closed : ∀ i, rowAwareGraph539 table (originalUnionColors542 cs table) i ≠ .unresolved := by
    intro i
    cases tag : (table i).label <;> simp [rowAwareGraph539,tag]
  have finite := exists_exact_finite_replay closed root
  have actual := original_full_union_graph_return_is_the_same_actual_return_for_all_fits542 compiled fit
    (authentic_row_aware_topology_preserves_every_child_kind539 original) root
  simpa [replayOriginalFullUnion542,replayRowAwareTable539,compiled,original] using
    And.intro (finite.1.trans actual) (finite.2.trans (not_congr actual))

theorem no_sign_is_emitted_for_an_unsupported_original_union_frame542
    (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n)
    (unsupported : compileOriginalFullUnionFrame542 s = none) {k : Nat} (cert : Wire n k) :
    replayOriginalFullUnion542 s pos table wires root cert = none := by
  simp [replayOriginalFullUnion542,unsupported]

end Yulang.G21OriginalKind535
