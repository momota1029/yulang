import Yulang.GeneralDeclarativeI65I74G21CarrierAndObservationEquivalence538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open FiniteWorklist (Path)
open CommonDeclaredNominalInspection (Kind)
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality checkPartition ExactPartition
  classOf partition_check_exact exact_classes_are_regular_observation_equality)
open CommonNominalFullCarrier (Equivalent)

def ReturnsToScopedCarrier538 (table : GraphTable537 n) (root : Fin n) : Prop :=
  ∃ child ∈ successors table.graph root, ∃ last,
    Path (successors table.graph) child last ∧ CarrierVertexSame538 (fun i => (table i).label) last root

theorem exact_table_return_is_a_nonempty_walk_to_same_scoped_carrier538
    {table : GraphTable537 n} (closed : ExactSortedClosure537 fun i => (table i).label) (root : Fin n) :
    ReturnsUpToEquality table.graph root ↔ ReturnsToScopedCarrier538 table root := by
  constructor
  · rintro ⟨child,edge,tail,walk,same⟩
    exact ⟨child,edge,tail,walk,
        (closed_typed_graph_equality_exactly_matches_scoped_invariant_carrier_equality538 closed tail root).mp same⟩
  · rintro ⟨child,edge,tail,walk,same⟩
    exact ⟨child,edge,tail,walk,
        (closed_typed_graph_equality_exactly_matches_scoped_invariant_carrier_equality538 closed tail root).mpr same⟩

theorem accepted_partition_classifies_exactly_the_scoped_carrier_equivalence538
    {table : GraphTable537 n} (closed : ExactSortedClosure537 fun i => (table i).label)
    {k : Nat} {wire : Wire n k} (good : checkPartition table.graph wire = true) (i j : Fin n) :
    classOf wire i = classOf wire j ↔ CarrierVertexSame538 (fun x => (table x).label) i j :=
  (exact_classes_are_regular_observation_equality (partition_check_exact.mp good) i j).trans
    (closed_typed_graph_equality_exactly_matches_scoped_invariant_carrier_equality538 closed i j)

theorem checked_source_table_replay_has_each_sign_iff_its_scoped_carrier_walk538
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires : Fin n → NativeNodeWire537 p n}
    (original : IndependentNativeTable537 s pos table wires) (root : Fin n) :
    ((∃ (k : Nat) (wire : Wire n k), replayNativeTable537 s pos table wires root wire = some true) ↔
        ReturnsToScopedCarrier538 table root) ∧
    ((∃ (k : Nat) (wire : Wire n k), replayNativeTable537 s pos table wires root wire = some false) ↔
        ¬ ReturnsToScopedCarrier538 table root) := by
  have old := exact_original_table_with_fixed_root_replays_its_scoped_quotient_return537 original root
  have bridge := exact_table_return_is_a_nonempty_walk_to_same_scoped_carrier538 original.1 root
  exact ⟨old.1.trans bridge,old.2.trans (not_congr bridge)⟩

theorem aligned_all_definition_wire_replays_same_scoped_carrier_walk538
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires : Fin n → NativeNodeWire537 p n} {alternatives}
    (allRows : checkSourceTableWithAlt537 s pos table wires alternatives = true) (root : Fin n) :
    ((∃ (k : Nat) (wire : Wire n k), replaySourceTableWithAlt537 s pos table wires alternatives root wire =
      some true) ↔ ReturnsToScopedCarrier538 table root) ∧
    ((∃ (k : Nat) (wire : Wire n k), replaySourceTableWithAlt537 s pos table wires alternatives root wire =
      some false) ↔ ¬ ReturnsToScopedCarrier538 table root) := by
  have native := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp
    ((Bool.and_eq_true_iff.mp allRows).1)
  have old := completed_alternative_table_replays_the_same_independently_checked_quotient537 allRows root
  have bridge := exact_table_return_is_a_nonempty_walk_to_same_scoped_carrier538 native.1 root
  exact ⟨old.1.trans bridge,old.2.trans (not_congr bridge)⟩

theorem same_carrier_at_two_checked_cells_is_not_required_to_have_same_typed_name538
    {table : GraphTable537 n} (closed : ExactSortedClosure537 fun i => (table i).label)
    (i j : Fin n) (value : (table i).label.kind = .value) :
    ObservationallyEqual table.graph i j ↔ (table j).label.kind = .value ∧
      Equivalent (sortedCarrier538 (fun x => (table x).label) i)
        (sortedCarrier538 (fun x => (table x).label) j) := by
  have exact := closed_typed_graph_equality_exactly_matches_scoped_invariant_carrier_equality538 closed i j
  simp only [CarrierVertexSame538,value,true_implies] at exact
  exact exact.trans (and_congr_left' eq_comm)

end Yulang.G21OriginalKind535
