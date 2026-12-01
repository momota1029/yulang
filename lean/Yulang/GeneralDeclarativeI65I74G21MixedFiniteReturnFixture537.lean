import Yulang.GeneralDeclarativeI65I74G21TypedFiniteGraph537

set_option maxRecDepth 14000
namespace Yulang.G21OriginalKind535.MixedReturn537

open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open FiniteWorklist (Path)
open Yulang.QuotientObservation471 (ReturnsUpToEquality Wire replay)

def orderedMixed537 : SortedGraph537 4 := fun j =>
  if j = 0 ∨ j = 1 then .nominal 9 [(.row,2),(.value,3),(.row,2),(.value,1)]
  else if j = 2 then .ground .emptyEffect else .ground (.valueBase .bool)

def graph537 := sortedToGraph537 orderedMixed537

theorem no_raw_edge_returns_to_the_unfolded_root537 :
    ∀ i : Fin 4, (0 : Fin 4) ∉ successors graph537 i := by
  decide +kernel

private theorem a_walk_to_vertex_with_no_incoming_edges_starts_there537 {first last : Fin 4}
    (walk : Path (successors graph537) first last)
    (unreachable : ∀ i : Fin 4, last ∉ successors graph537 i) : first = last := by
  induction walk with
  | nil => rfl
  | cons step rest ih =>
    have same := ih unreachable
    exact False.elim (unreachable _ (same ▸ step))

theorem no_exact_vertex_return_but_equal_structural_return537 :
    (¬ ∃ child ∈ successors graph537 0, Path (successors graph537) child 0) ∧
    ReturnsUpToEquality graph537 0 := by
  constructor
  · rintro ⟨child,edge,walk⟩
    have same := a_walk_to_vertex_with_no_incoming_edges_starts_there537 walk no_raw_edge_returns_to_the_unfolded_root537
    exact no_raw_edge_returns_to_the_unfolded_root537 0 (same ▸ edge)
  · refine ⟨1,by decide +kernel,1,.nil _,?_⟩
    intro depth
    cases depth with
    | zero => rfl
    | succ d => rfl

theorem finite_typed_quotient_detects_the_unfolded_root_structural_return537 :
    checkSortedClosure537 orderedMixed537 = true ∧
    (∃ (k : Nat) (w : Wire 4 k), replay graph537 0 w = some true) ∧
    ¬ (∃ (k : Nat) (w : Wire 4 k), replay graph537 0 w = some false) := by
  have kindOK : checkSortedClosure537 orderedMixed537 = true := by decide +kernel
  have exact := actual_partition_replay_for_verified_typed_graph_reflects_structural_returns537 kindOK 0
  have yes := no_exact_vertex_return_but_equal_structural_return537.2
  exact ⟨kindOK,exact.1.mpr yes,fun no => exact.2.mp no yes⟩

def badChannel537 : SortedGraph537 4 := fun j =>
  if j = 0 then .nominal 9 [(.value,2),(.value,3),(.row,2),(.value,1)]
  else orderedMixed537 j

def leftUnresolved537 : SortedGraph537 4 := fun j =>
  if j = 3 then .unresolved .value else orderedMixed537 j

theorem wrong_kind_or_unknown_unused_leaf_cannot_pass_closed_table537 :
    checkSortedClosure537 badChannel537 = false ∧
    checkSortedClosure537 leftUnresolved537 = false ∧
    ¬ ObservationallyEqual graph537 2 3 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro h
  have exact := typed_graph_observational_equality_never_identifies_different_channels537
    (g:=orderedMixed537) (by decide +kernel) h
  cases exact

end Yulang.G21OriginalKind535.MixedReturn537
