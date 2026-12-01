import Yulang.GeneralDeclarativeI65I74G21NativeSeedFullUnion543
import Yulang.GeneralDeclarativeI65I74G21FullUnionConcreteGraphCounterfit542

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality exists_exact_finite_replay)

def selectedNativeUnionFit543 (s : State) (seed : Model)
    (cs : List UnionRowConstraint541) (names : List Nat) : Model :=
  restoreFullUnionFrameModel542 s seed
    (oneActualUnionSeparatingAssignment542 cs (allNamedUnionQueries542 names))

theorem the_finite_union_separator_materializes_one_genuine_original_fit_from_its_native_seed543
    {s : State} {cs : List UnionRowConstraint541} {seed : Model}
    (compiled : compileNativeSeedUnionFrame543 s = some cs) (oldFit : Fits (nativeSeedFrame543 s) seed)
    (names : List Nat) :
    Fits s (selectedNativeUnionFit543 s seed cs names) :=
  a_structural_native_seed_and_fitting_rows_construct_a_genuine_original_full_fit543 compiled oldFit
    (the_one_common_union_separator_satisfies_all_actual_written_premises542 _ _)

theorem selected_native_seed_fit_realizes_every_named_class_of_the_compiled_source543
    (s : State) (seed : Model) (cs : List UnionRowConstraint541) (names : List Nat)
    {a b : Nat} (ha : a ∈ names) (hb : b ∈ names) :
    unionNamedClass542 cs names a = unionNamedClass542 cs names b ↔
      ((selectedNativeUnionFit543 s seed cs names).assignment a).2 =
        ((selectedNativeUnionFit543 s seed cs names).assignment b).2 :=
  computed_union_classes_match_actual_row_values_in_the_single_named_separator542 cs names ha hb

theorem verified_native_union_classes_are_exactly_row_equality_in_every_original_fit543
    {s : State} {cs : List UnionRowConstraint541} {seed : Model}
    (compiled : compileNativeSeedUnionFrame543 s = some cs) (old : Fits (nativeSeedFrame543 s) seed)
    (names : List Nat) {a b : Nat} (ha : a ∈ names) (hb : b ∈ names) :
    unionNamedClass542 cs names a = unionNamedClass542 cs names b ↔
      ∀ m, Fits s m → (m.assignment a).2 = (m.assignment b).2 := by
  constructor
  · intro same m hm
    exact (finite_union_named_colors_identify_exactly_equal_effects_on_the_roster542 cs names ha).mp
      same m.assignment (every_original_full_fit_satisfies_the_proved_tautology_aware_union_compilation543 compiled hm)
  · intro all
    exact (selected_native_seed_fit_realizes_every_named_class_of_the_compiled_source543
      s seed cs names ha hb).mpr (all _ (the_finite_union_separator_materializes_one_genuine_original_fit_from_its_native_seed543
        compiled old names))



def replayNativeUnionOriginal543 (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n) {k : Nat} (cert : Wire n k) : Option Bool := do
  let cs ← compileNativeSeedUnionFrame543 s
  replayRowAwareTable539 s pos table wires (originalUnionColors542 cs table) root cert

theorem selected_native_union_fit_realizes_all_original_typed_vertices543
    (s : State) (seed : Model) (cs : List UnionRowConstraint541) (table : RowAwareTable539 n) :
    ExactModelRowColors539 table
      (RowsOfOldModel539 (selectedNativeUnionFit543 s seed cs (knownRowNames539 table)))
      (originalUnionColors542 cs table) := by
  intro i j a b left right
  exact selected_native_seed_fit_realizes_every_named_class_of_the_compiled_source543 s seed cs
    (knownRowNames539 table) (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := i) left)
    (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := j) right)

theorem verified_native_colors_are_sound_in_every_genuine_original_fit543
    {s : State} {seed : Model} {cs : List UnionRowConstraint541}
    (compiled : compileNativeSeedUnionFrame543 s = some cs) (fit : Fits (nativeSeedFrame543 s) seed)
    (table : RowAwareTable539 n) :
    ColorsSoundInEveryOriginalFit542 s table (originalUnionColors542 cs table) := by
  intro i j a b left right same
  exact (verified_native_union_classes_are_exactly_row_equality_in_every_original_fit543
    compiled fit (knownRowNames539 table)
    (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := i) left)
    (every_symbolic_row_has_its_original_name_in_the_computed_roster539 (table := table) (i := j) right)).mp same

theorem native_union_graph_return_is_an_original_uniform_return543
    {s : State} {seed : Model} {cs} {table : RowAwareTable539 n}
    (compiled : compileNativeSeedUnionFrame543 s = some cs) (fit : Fits (nativeSeedFrame543 s) seed)
    (kinded : RowAwareKinds539 table) (root : Fin n) :
    ReturnsUpToEquality (rowAwareGraph539 table (originalUnionColors542 cs table)) root ↔
      SameActualWalkForEveryFit539 s table root := by
  have next : successors (rowAwareGraph539 table (originalUnionColors542 cs table)) =
      successors (commonRowGraph539 s table) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table _ _)
  have eqVertex (i j : Fin n) :=
    any_exact_realized_coloring_characterizes_all_original_fits542 kinded
      (the_finite_union_separator_materializes_one_genuine_original_fit_from_its_native_seed543 compiled fit (knownRowNames539 table))
      (selected_native_union_fit_realizes_all_original_typed_vertices543 s seed cs table)
      (verified_native_colors_are_sound_in_every_genuine_original_fit543 compiled fit table) i j
  unfold SameActualWalkForEveryFit539
  constructor
  · rintro ⟨child,edge,last,walk,eq⟩
    rw [next] at edge walk
    exact ⟨child,edge,last,walk,(eqVertex last root).mp eq⟩
  · rintro ⟨child,edge,last,walk,all⟩
    rw [← next] at edge walk
    exact ⟨child,edge,last,walk,(eqVertex last root).mpr all⟩

theorem native_union_replay_has_exact_signs_on_the_original_source543
    {s : State} {seed : Model} {cs} {pos : Positions p} {table : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n}
    (compiled : compileNativeSeedUnionFrame543 s = some cs) (fit : Fits (nativeSeedFrame543 s) seed)
    (original : checkRowAwareTable539 s pos table wires = true) (root : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replayNativeUnionOriginal543 s pos table wires root w = some true) ↔
      SameActualWalkForEveryFit539 s table root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayNativeUnionOriginal543 s pos table wires root w = some false) ↔
      ¬ SameActualWalkForEveryFit539 s table root) := by
  have closed : ∀ i, rowAwareGraph539 table (originalUnionColors542 cs table) i ≠ .unresolved := by
    intro i
    cases tag : (table i).label <;> simp [rowAwareGraph539,tag]
  have finite := exists_exact_finite_replay closed root
  have actual := native_union_graph_return_is_an_original_uniform_return543 compiled fit
    (authentic_row_aware_topology_preserves_every_child_kind539 original) root
  simpa [replayNativeUnionOriginal543,replayRowAwareTable539,compiled,original] using
    And.intro (finite.1.trans actual) (finite.2.trans (not_congr actual))

theorem an_unsupported_native_union_frame_produces_no_graph_sign543
    (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n)
    (unsupported : compileNativeSeedUnionFrame543 s = none) {k : Nat} (cert : Wire n k) :
    replayNativeUnionOriginal543 s pos table wires root cert = none := by
  simp [replayNativeUnionOriginal543,unsupported]



theorem a_native_union_negative_certificate_reconstructs_an_actual_old_no_return_fit543
    {s : State} {seed : Model} {cs} {pos : Positions p} {table : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n}
    (read : compileNativeSeedUnionFrame543 s = some cs) (old : Fits (nativeSeedFrame543 s) seed)
    (source : checkRowAwareTable539 s pos table wires = true) (root : Fin n)
    {k : Nat} {cert : Wire n k}
    (bad : replayNativeUnionOriginal543 s pos table wires root cert = some false) :
    let counter := selectedNativeUnionFit543 s seed cs (knownRowNames539 table)
    Fits s counter ∧ ¬ ReturnsInInterpretedRows539 table (originalUnionColors542 cs table)
      (RowsOfOldModel539 counter) root := by
  let counter := selectedNativeUnionFit543 s seed cs (knownRowNames539 table)
  have kinded := authentic_row_aware_topology_preserves_every_child_kind539 source
  have no := (native_union_replay_has_exact_signs_on_the_original_source543
    read old source root).2.mp ⟨k,cert,bad⟩
  refine ⟨the_finite_union_separator_materializes_one_genuine_original_fit_from_its_native_seed543 read old _,?_⟩
  intro returns
  have eqColors := selected_native_union_fit_realizes_all_original_typed_vertices543 s seed cs table
  exact no ((native_union_graph_return_is_an_original_uniform_return543
    read old kinded root).mp
    ((when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
      kinded eqColors root).mpr returns))

theorem an_actual_old_no_return_fit_yields_a_negative_native_union_certificate543
    {s : State} {seed : Model} {cs} {pos : Positions p} {table : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n}
    (read : compileNativeSeedUnionFrame543 s = some cs) (old : Fits (nativeSeedFrame543 s) seed)
    (source : checkRowAwareTable539 s pos table wires = true) (root : Fin n)
    {badModel : Model} (fit : Fits s badModel)
    (noReturn : ¬ ReturnsInInterpretedRows539 table (originalUnionColors542 cs table)
      (RowsOfOldModel539 badModel) root) :
    ∃ (k : Nat) (cert : Wire n k), replayNativeUnionOriginal543 s pos table wires root cert = some false := by
  apply (native_union_replay_has_exact_signs_on_the_original_source543 read old source root).2.mpr
  rintro ⟨child,hChild,last,walk,all⟩
  have next : CommonRoleRegularGraph.successors (commonRowGraph539 s table) =
      CommonRoleRegularGraph.successors (rowAwareGraph539 table (originalUnionColors542 cs table)) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table _ _)
  change child ∈ CommonRoleRegularGraph.successors (commonRowGraph539 s table) root at hChild
  change FiniteWorklist.Path (CommonRoleRegularGraph.successors (commonRowGraph539 s table)) child last at walk
  rw [next] at hChild walk
  exact noReturn ⟨child,hChild,last,walk,all badModel fit⟩

end Yulang.G21OriginalKind535
