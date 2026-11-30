import Yulang.GeneralDeclarativeI65I74G21NativeGraphTickets537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (ReturnsUpToEquality Wire replay)

def checkExports537 (table : GraphTable537 n) : Bool :=
  (List.finRange n).all fun i =>
    match (table i).exportKey with
    | none => true
    | some key => (List.finRange n).all fun j =>
      decide ((table j).exportKey = some key → i = j)

theorem checked_exported_names_have_exactly_one_typed_coordinate537 (table : GraphTable537 n) :
    checkExports537 table = true ↔
      ∀ i j key, (table i).exportKey = some key → (table j).exportKey = some key → i = j := by
  constructor
  · intro h i j key left right
    have localOK := List.all_eq_true.mp h i (by simp)
    change (match (table i).exportKey with
      | none => true
      | some key => (List.finRange n).all fun j =>
        decide ((table j).exportKey = some key → i = j)) = true at localOK
    rw [left] at localOK
    have exact := List.all_eq_true.mp localOK j (by simp)
    exact of_decide_eq_true exact right
  · intro unique
    unfold checkExports537
    apply List.all_eq_true.mpr
    intro i _
    cases found : (table i).exportKey with
    | none => rfl
    | some key =>
      apply List.all_eq_true.mpr
      intro j _
      exact decide_eq_true (unique i j key found)

def checkedNativeSourceTable537 (s : State) (pos : Positions p) (table : GraphTable537 n)
    (wires : Fin n → NativeNodeWire537 p n) : Bool :=
  checkSortedClosure537 (fun i => (table i).label) && checkExports537 table &&
    (List.finRange n).all fun i => decide (readNativeNodeWire537 s pos table (wires i) = some (table i))

def IndependentNativeTable537 (s : State) (pos : Positions p) (table : GraphTable537 n)
    (wires : Fin n → NativeNodeWire537 p n) : Prop :=
  ExactSortedClosure537 (fun i => (table i).label) ∧
  (∀ i j key, (table i).exportKey = some key → (table j).exportKey = some key → i = j) ∧
  ∀ i, ExactNativeNodeWire537 s pos table (wires i) (table i)

theorem native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires} :
    checkedNativeSourceTable537 s pos table wires = true ↔ IndependentNativeTable537 s pos table wires := by
  simp [checkedNativeSourceTable537,IndependentNativeTable537,
    typed_graph_closure_is_exactly_total_and_kind_correct537,
    checked_exported_names_have_exactly_one_typed_coordinate537,
    List.all_eq_true,native_node_wire_replays_iff_exact_original_parent_or_leaf537,and_assoc]

def GraphTable537.graph (table : GraphTable537 n) :=
  sortedToGraph537 (fun i => (table i).label)

def replayNativeTable537 (s : State) (pos : Positions p) (table : GraphTable537 n)
    (wires : Fin n → NativeNodeWire537 p n) (i : Fin n) {k : Nat} (claim : Wire n k) : Option Bool :=
  if checkedNativeSourceTable537 s pos table wires then replay table.graph i claim else none

theorem exact_original_table_with_fixed_root_replays_its_scoped_quotient_return537
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires}
    (exact : IndependentNativeTable537 s pos table wires) (i : Fin n) :
    ((∃ (k : Nat) (claim : Wire n k), replayNativeTable537 s pos table wires i claim = some true) ↔
      ReturnsUpToEquality table.graph i) ∧
    ((∃ (k : Nat) (claim : Wire n k), replayNativeTable537 s pos table wires i claim = some false) ↔
      ¬ ReturnsUpToEquality table.graph i) := by
  have verified := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mpr exact
  have ready := (typed_graph_closure_is_exactly_total_and_kind_correct537 _).mpr exact.1
  have semantics := actual_partition_replay_for_verified_typed_graph_reflects_structural_returns537 ready i
  simpa [replayNativeTable537,verified,GraphTable537.graph] using semantics

theorem an_incomplete_or_unmarked_source_table_is_neither_a_positive_nor_negative_receipt537
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires}
    (lacking : ¬ IndependentNativeTable537 s pos table wires) (i : Fin n)
    {k : Nat} (claim : Wire n k) :
    replayNativeTable537 s pos table wires i claim = none := by
  have h := mt native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp lacking
  simp [replayNativeTable537,h]

end Yulang.G21OriginalKind535
