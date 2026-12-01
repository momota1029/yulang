import Yulang.GeneralDeclarativeI65I74G21NestedVisibleSeedFrame544
import Yulang.GeneralDeclarativeI65I74G21FullUnionConcreteGraphCounterfit542

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality exists_exact_finite_replay)

def selectedNestedVisibleUnionFit544 (s : State) (seed : Model)
    (cs : List UnionRowConstraint541) (names : List Nat) : Model :=
  restoreFullUnionFrameModel542 s seed
    (oneActualUnionSeparatingAssignment542 cs (allNamedUnionQueries542 names))

theorem the_nested_visible_value_seed_separator_materializes_a_genuine_original_fit544
    {s : State} {cs : List UnionRowConstraint541} {kept : List (Atom Nat)} {seed : Model}
    (compiled : compileNestedVisibleUnionFrame544 s = some (cs,kept)) (oldFit : Fits (retainedValueSeedFrame543 s kept) seed)
    (names : List Nat) :
    Fits s (selectedNestedVisibleUnionFit544 s seed cs names) :=
  every_nested_visible_row_solution_rebuilds_one_original_fit_with_its_retained_values544 compiled oldFit
    (the_one_common_union_separator_satisfies_all_actual_written_premises542 _ _)

theorem nested_visible_value_separator_realizes_every_named_class544
    (s : State) (seed : Model) (cs : List UnionRowConstraint541) (names : List Nat)
    {a b : Nat} (ha : a ∈ names) (hb : b ∈ names) :
    unionNamedClass542 cs names a = unionNamedClass542 cs names b ↔
      ((selectedNestedVisibleUnionFit544 s seed cs names).assignment a).2 =
        ((selectedNestedVisibleUnionFit544 s seed cs names).assignment b).2 :=
  computed_union_classes_match_actual_row_values_in_the_single_named_separator542 cs names ha hb

theorem nested_visible_value_source_classes_are_exact_for_every_original_fit544
    {s : State} {cs : List UnionRowConstraint541} {kept : List (Atom Nat)} {seed : Model}
    (compiled : compileNestedVisibleUnionFrame544 s = some (cs,kept)) (old : Fits (retainedValueSeedFrame543 s kept) seed)
    (names : List Nat) {a b : Nat} (ha : a ∈ names) (hb : b ∈ names) :
    unionNamedClass542 cs names a = unionNamedClass542 cs names b ↔
      ∀ m, Fits s m → (m.assignment a).2 = (m.assignment b).2 := by
  constructor
  · intro same m hm
    exact (finite_union_named_colors_identify_exactly_equal_effects_on_the_roster542 cs names ha).mp
      same m.assignment (every_original_fit_yields_the_exact_nested_visible_seed_and_row_slice544 compiled hm).2
  · intro all
    exact (nested_visible_value_separator_realizes_every_named_class544
      s seed cs names ha hb).mpr (all _ (the_nested_visible_value_seed_separator_materializes_a_genuine_original_fit544
        compiled old names))



def replayNestedVisibleUnionOriginal544 (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n) {k : Nat} (cert : Wire n k) : Option Bool := do
  let (cs,_) ← compileNestedVisibleUnionFrame544 s
  replayRowAwareTable539 s pos table wires (originalUnionColors542 cs table) root cert

theorem nested_visible_value_separator_realizes_all_original_typed_vertices544
    (s : State) (seed : Model) (cs : List UnionRowConstraint541) (table : RowAwareTable539 n) :
    ExactModelRowColors539 table
      (RowsOfOldModel539 (selectedNestedVisibleUnionFit544 s seed cs (knownRowNames539 table)))
      (originalUnionColors542 cs table) := by
  intro i j a b left right
  exact nested_visible_value_separator_realizes_every_named_class544 s seed cs
    (knownRowNames539 table) (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := i) left)
    (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := j) right)

theorem nested_visible_value_colors_are_sound_in_every_original_fit544
    {s : State} {seed : Model} {cs : List UnionRowConstraint541} {kept : List (Atom Nat)}
    (compiled : compileNestedVisibleUnionFrame544 s = some (cs,kept)) (fit : Fits (retainedValueSeedFrame543 s kept) seed)
    (table : RowAwareTable539 n) :
    ColorsSoundInEveryOriginalFit542 s table (originalUnionColors542 cs table) := by
  intro i j a b left right same
  exact (nested_visible_value_source_classes_are_exact_for_every_original_fit544
    compiled fit (knownRowNames539 table)
    (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := i) left)
    (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := j) right)).mp same

theorem nested_visible_value_graph_returns_exactly_when_one_original_walk_returns_in_every_fit544
    {s : State} {seed : Model} {cs} {kept : List (Atom Nat)} {table : RowAwareTable539 n}
    (compiled : compileNestedVisibleUnionFrame544 s = some (cs,kept)) (fit : Fits (retainedValueSeedFrame543 s kept) seed)
    (kinded : RowAwareKinds539 table) (root : Fin n) :
    ReturnsUpToEquality (rowAwareGraph539 table (originalUnionColors542 cs table)) root ↔
      SameActualWalkForEveryFit539 s table root := by
  have next : successors (rowAwareGraph539 table (originalUnionColors542 cs table)) =
      successors (commonRowGraph539 s table) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table _ _)
  have eqVertex (i j : Fin n) :=
    any_exact_realized_coloring_characterizes_all_original_fits542 kinded
      (the_nested_visible_value_seed_separator_materializes_a_genuine_original_fit544 compiled fit (knownRowNames539 table))
      (nested_visible_value_separator_realizes_all_original_typed_vertices544 s seed cs table)
      (nested_visible_value_colors_are_sound_in_every_original_fit544 compiled fit table) i j
  unfold SameActualWalkForEveryFit539
  constructor
  · rintro ⟨child,edge,last,walk,eq⟩
    rw [next] at edge walk
    exact ⟨child,edge,last,walk,(eqVertex last root).mp eq⟩
  · rintro ⟨child,edge,last,walk,all⟩
    rw [← next] at edge walk
    exact ⟨child,edge,last,walk,(eqVertex last root).mpr all⟩

theorem nested_visible_value_union_replay_has_both_original_only_signs544
    {s : State} {seed : Model} {cs} {kept : List (Atom Nat)} {pos : Positions p} {table : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n}
    (compiled : compileNestedVisibleUnionFrame544 s = some (cs,kept)) (fit : Fits (retainedValueSeedFrame543 s kept) seed)
    (original : checkRowAwareTable539 s pos table wires = true) (root : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replayNestedVisibleUnionOriginal544 s pos table wires root w = some true) ↔
      SameActualWalkForEveryFit539 s table root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayNestedVisibleUnionOriginal544 s pos table wires root w = some false) ↔
      ¬ SameActualWalkForEveryFit539 s table root) := by
  have closed : ∀ i, rowAwareGraph539 table (originalUnionColors542 cs table) i ≠ .unresolved := by
    intro i
    cases tag : (table i).label <;> simp [rowAwareGraph539,tag]
  have finite := exists_exact_finite_replay closed root
  have actual := nested_visible_value_graph_returns_exactly_when_one_original_walk_returns_in_every_fit544 compiled fit
    (authentic_row_aware_topology_preserves_every_child_kind539 original) root
  simpa [replayNestedVisibleUnionOriginal544,replayRowAwareTable539,compiled,original] using
    And.intro (finite.1.trans actual) (finite.2.trans (not_congr actual))

theorem an_unsupported_nested_visible_value_frame_produces_no_graph_sign544
    (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n)
    (unsupported : compileNestedVisibleUnionFrame544 s = none) {k : Nat} (cert : Wire n k) :
    replayNestedVisibleUnionOriginal544 s pos table wires root cert = none := by
  simp [replayNestedVisibleUnionOriginal544,unsupported]



theorem nested_visible_value_negative_certificate_constructs_one_actual_no_return_fit544
    {s : State} {seed : Model} {cs} {kept : List (Atom Nat)} {pos : Positions p} {table : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n}
    (read : compileNestedVisibleUnionFrame544 s = some (cs,kept)) (old : Fits (retainedValueSeedFrame543 s kept) seed)
    (source : checkRowAwareTable539 s pos table wires = true) (root : Fin n)
    {k : Nat} {cert : Wire n k}
    (bad : replayNestedVisibleUnionOriginal544 s pos table wires root cert = some false) :
    let counter := selectedNestedVisibleUnionFit544 s seed cs (knownRowNames539 table)
    Fits s counter ∧ ¬ ReturnsInInterpretedRows539 table (originalUnionColors542 cs table)
      (RowsOfOldModel539 counter) root := by
  let counter := selectedNestedVisibleUnionFit544 s seed cs (knownRowNames539 table)
  have kinded := authentic_row_aware_topology_preserves_every_child_kind539 source
  have no := (nested_visible_value_union_replay_has_both_original_only_signs544
    read old source root).2.mp ⟨k,cert,bad⟩
  refine ⟨the_nested_visible_value_seed_separator_materializes_a_genuine_original_fit544 read old _,?_⟩
  intro returns
  have eqColors := nested_visible_value_separator_realizes_all_original_typed_vertices544 s seed cs table
  exact no ((nested_visible_value_graph_returns_exactly_when_one_original_walk_returns_in_every_fit544
    read old kinded root).mp
    ((when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
      kinded eqColors root).mpr returns))

theorem an_actual_original_no_return_fit_gives_a_negative_nested_visible_value_certificate544
    {s : State} {seed : Model} {cs} {kept : List (Atom Nat)} {pos : Positions p} {table : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n}
    (read : compileNestedVisibleUnionFrame544 s = some (cs,kept)) (old : Fits (retainedValueSeedFrame543 s kept) seed)
    (source : checkRowAwareTable539 s pos table wires = true) (root : Fin n)
    {badModel : Model} (fit : Fits s badModel)
    (noReturn : ¬ ReturnsInInterpretedRows539 table (originalUnionColors542 cs table)
      (RowsOfOldModel539 badModel) root) :
    ∃ (k : Nat) (cert : Wire n k), replayNestedVisibleUnionOriginal544 s pos table wires root cert = some false := by
  apply (nested_visible_value_union_replay_has_both_original_only_signs544 read old source root).2.mpr
  rintro ⟨child,hChild,last,walk,all⟩
  have next : CommonRoleRegularGraph.successors (commonRowGraph539 s table) =
      CommonRoleRegularGraph.successors (rowAwareGraph539 table (originalUnionColors542 cs table)) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table _ _)
  change child ∈ CommonRoleRegularGraph.successors (commonRowGraph539 s table) root at hChild
  change FiniteWorklist.Path (CommonRoleRegularGraph.successors (commonRowGraph539 s table)) child last at walk
  rw [next] at hChild walk
  exact noReturn ⟨child,hChild,last,walk,all badModel fit⟩

end Yulang.G21OriginalKind535
