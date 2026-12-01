import Yulang.GeneralDeclarativeI65I74G21DeclaredFiniteUnrollSemantics538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind Registry)
open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (observe View ObservationallyEqual)
open FiniteWorklist (Path)
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality replay exists_exact_finite_replay)

theorem same_erased_observation_does_not_merge_a_row_and_a_value538
    {g : SortedGraph537 n} {reg : Registry} (closed : ExactSortedClosure537 g)
    (declared : ScopedDeclaredRegistry538 g reg) {i j : Fin n}
    (value : (g i).kind = .value)
    (same : ObservationallyEqual (erasedDeclaredGraph538 g reg) i j) :
    (g j).kind = .value := by
  cases kind : (g j).kind with
  | value => rfl
  | row =>
    have notSame := same 1
    have row := a_verified_row_vertex_is_an_empty_effect_ground538 closed kind
    rcases closed_sorted_value_is_a_base_or_a_nominal538 closed i value with ⟨base,left⟩|⟨key,edges,left⟩
    · simp only [observe,erasedDeclaredGraph538,left,row,SortedNode537.node,View.scalar.injEq] at notSame
      have impossible := ground_color_codes_are_injective537 notSame
      cases impossible
    · obtain ⟨decl,existsDecl,_⟩ := declared i key edges left
      simp [observe,erasedDeclaredGraph538,left,row,SortedNode537.node,existsDecl] at notSame

def DeclaredUnrollReturns538 (g : SortedGraph537 n) (reg : Registry) (root : Fin n) : Prop :=
  let graph := erasedDeclaredGraph538 g reg
  ∃ child ∈ successors graph root, ∃ last,
    Path (successors graph) child last ∧ (g last).kind = .value ∧
      EqualInAllDeclaredUnrolls538 g reg last root

theorem the_erased_graph_returns_exactly_to_equal_finite_declared_value_unrolls538
    {g : SortedGraph537 n} {reg : Registry} (closed : ExactSortedClosure537 g)
    (declared : ScopedDeclaredRegistry538 g reg) (root : Fin n) (value : (g root).kind = .value) :
    ReturnsUpToEquality (erasedDeclaredGraph538 g reg) root ↔ DeclaredUnrollReturns538 g reg root := by
  constructor
  · rintro ⟨child,edge,last,walk,eq⟩
    have target := same_erased_observation_does_not_merge_a_row_and_a_value538 closed declared value (fun d => (eq d).symm)
    exact ⟨child,edge,last,walk,target,
      (erased_graph_equals_exact_bidirectional_comparison_of_all_finite_declared_unrolls538 closed declared target value).mp eq⟩
  · rintro ⟨child,edge,last,walk,target,eq⟩
    exact ⟨child,edge,last,walk,
      (erased_graph_equals_exact_bidirectional_comparison_of_all_finite_declared_unrolls538 closed declared target value).mpr eq⟩

def replayDeclaredUnroll538 (s : State) (pos : Positions p) (table : GraphTable537 n)
    (wires : Fin n → NativeNodeWire537 p n) (reg : Registry) (root : Fin n)
    {k : Nat} (claim : Wire n k) : Option Bool :=
  let g : SortedGraph537 n := fun i => (table i).label
  if decide (reg = s.modes) && checkedNativeSourceTable537 s pos table wires &&
      checkScopedDeclaredRegistry538 g reg && decide ((g root).kind = .value)
  then replay (erasedDeclaredGraph538 g reg) root claim else none

theorem the_declared_unroll_replay_reflects_both_signs_of_its_independent_walk538
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires : Fin n → NativeNodeWire537 p n}
    {reg : Registry} (authoritative : reg = s.modes)
    (source : IndependentNativeTable537 s pos table wires)
    (decl : ScopedDeclaredRegistry538 (fun i => (table i).label) reg)
    (root : Fin n) (value : (table root).label.kind = .value) :
    ((∃ (k : Nat) (w : Wire n k), replayDeclaredUnroll538 s pos table wires reg root w = some true) ↔
      DeclaredUnrollReturns538 (fun i => (table i).label) reg root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayDeclaredUnroll538 s pos table wires reg root w = some false) ↔
      ¬ DeclaredUnrollReturns538 (fun i => (table i).label) reg root) := by
  subst reg
  have yes := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mpr source
  have tables := (declared_registry_check_reads_actual_arity_and_ordered_kinds538 _ _).mpr decl
  have valid := exists_exact_finite_replay (declared_erased_graph_has_no_unresolved_vertices_when_both_checks_hold538 source.1 decl) root
  have path := the_erased_graph_returns_exactly_to_equal_finite_declared_value_unrolls538 source.1 decl root value
  have result := And.intro (valid.1.trans path) (valid.2.trans (not_congr path))
  simpa [replayDeclaredUnroll538,yes,tables,value] using result

theorem erased_declared_replay_refuses_an_unverified_registry_instead_of_giving_a_sign538
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires : Fin n → NativeNodeWire537 p n}
    {reg : Registry} (wrong : ¬ ScopedDeclaredRegistry538 (fun i => (table i).label) reg)
    (root : Fin n) {k : Nat} (wire : Wire n k) :
    replayDeclaredUnroll538 s pos table wires reg root wire = none := by
  have no : checkScopedDeclaredRegistry538 (fun i => (table i).label) reg = false := by
    cases hit : checkScopedDeclaredRegistry538 (fun i => (table i).label) reg
    · rfl
    · exact False.elim (wrong ((declared_registry_check_reads_actual_arity_and_ordered_kinds538 _ _).mp hit))
  simp [replayDeclaredUnroll538,no]


theorem an_unverified_variance_registry_cannot_give_a_declared_unroll_sign538
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires : Fin n → NativeNodeWire537 p n}
    {reg : Registry} (foreign : reg ≠ s.modes) (root : Fin n) {k : Nat} (wire : Wire n k) :
    replayDeclaredUnroll538 s pos table wires reg root wire = none := by
  simp [replayDeclaredUnroll538,foreign]

end Yulang.G21OriginalKind535
