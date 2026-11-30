import Yulang.GeneralDeclarativeI65I74G21TypedGuardedUniqueness538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleRegularGraph (successors)
open FiniteWorklist (Path)
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire)
open CommonNominalFullCarrier (Ty Equivalent subtype_trans)

theorem typed_equivalence_is_transitive538 {a b c : Ty} (one : Equivalent a b) (two : Equivalent b c) :
    Equivalent a c := ⟨subtype_trans one.1 two.1,subtype_trans two.2 one.2⟩

def SameInTypedSolution538 (g : SortedGraph537 n) (m : TypedVertexModel538 n) (i j : Fin n) : Prop :=
  (g i).kind = (g j).kind ∧
    ((g i).kind = .value → Equivalent (m.values i) (m.values j)) ∧
    ((g i).kind = .row → m.effects i = m.effects j)

theorem comparison_in_each_genuine_typed_solution_is_exactly_canonical538
    {g : SortedGraph537 n} {m : TypedVertexModel538 n} (closed : ExactSortedClosure537 g)
    (fit : TypedGuardedFits538 g m) (i j : Fin n) :
    SameInTypedSolution538 g m i j ↔ CarrierVertexSame538 g i j := by
  constructor
  · rintro ⟨k,same,_⟩
    refine ⟨k,fun kind => ?_⟩
    have left := all_typed_guarded_models_interpret_value_vertices_up_to_regular_carrier_equality538 closed fit i kind
    have right := all_typed_guarded_models_interpret_value_vertices_up_to_regular_carrier_equality538 closed fit j (k.symm.trans kind)
    exact typed_equivalence_is_transitive538
      (typed_equivalence_is_transitive538 ⟨left.2,left.1⟩ (same kind)) right
  · rintro ⟨k,same⟩
    refine ⟨k,?_,?_⟩
    · intro kind
      have left := all_typed_guarded_models_interpret_value_vertices_up_to_regular_carrier_equality538 closed fit i kind
      have right := all_typed_guarded_models_interpret_value_vertices_up_to_regular_carrier_equality538 closed fit j (k.symm.trans kind)
      exact typed_equivalence_is_transitive538
        (typed_equivalence_is_transitive538 left (same kind)) ⟨right.2,right.1⟩
    · intro kind
      exact (an_actual_typed_fitted_row_is_empty_in_the_supported_fragment538 closed fit kind).trans
        (an_actual_typed_fitted_row_is_empty_in_the_supported_fragment538 closed fit (k.symm.trans kind)).symm

theorem agreement_in_all_typed_solutions_is_nonvacuous_and_reflects_the_carrier538
    {g : SortedGraph537 n} (closed : ExactSortedClosure537 g) (i j : Fin n) :
    (∀ m, TypedGuardedFits538 g m → SameInTypedSolution538 g m i j) ↔ CarrierVertexSame538 g i j := by
  constructor
  · intro all
    have concrete := scoped_carrier_supplies_a_genuine_typed_model_of_every_closed_table538 closed
    exact (comparison_in_each_genuine_typed_solution_is_exactly_canonical538 closed concrete i j).mp (all _ concrete)
  · intro same _ fit
    exact (comparison_in_each_genuine_typed_solution_is_exactly_canonical538 closed fit i j).mpr same

def ReturnsInEveryTypedSolution538 (table : GraphTable537 n) (root : Fin n) : Prop :=
  let g : SortedGraph537 n := fun i => (table i).label
  ∃ child ∈ successors table.graph root, ∃ endVertex,
    Path (successors table.graph) child endVertex ∧
      ∀ m, TypedGuardedFits538 g m → SameInTypedSolution538 g m endVertex root

theorem table_return_is_exactly_the_same_typed_value_in_all_typed_solutions538
    {table : GraphTable537 n} (closed : ExactSortedClosure537 fun i => (table i).label) (root : Fin n) :
    ReturnsToScopedCarrier538 table root ↔ ReturnsInEveryTypedSolution538 table root := by
  constructor
  · rintro ⟨child,edge,last,walk,eq⟩
    exact ⟨child,edge,last,walk,(agreement_in_all_typed_solutions_is_nonvacuous_and_reflects_the_carrier538 closed ..).mpr eq⟩
  · rintro ⟨child,edge,last,walk,eq⟩
    exact ⟨child,edge,last,walk,(agreement_in_all_typed_solutions_is_nonvacuous_and_reflects_the_carrier538 closed ..).mp eq⟩

theorem original_typed_receipts_replay_both_signs_against_nonvacuous_typed_solutions538
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires : Fin n → NativeNodeWire537 p n}
    (source : IndependentNativeTable537 s pos table wires) (root : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replayNativeTable537 s pos table wires root w = some true) ↔
       ReturnsInEveryTypedSolution538 table root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayNativeTable537 s pos table wires root w = some false) ↔
       ¬ ReturnsInEveryTypedSolution538 table root) := by
  have old := checked_source_table_replay_has_each_sign_iff_its_scoped_carrier_walk538 source root
  have same := table_return_is_exactly_the_same_typed_value_in_all_typed_solutions538 source.1 root
  exact ⟨old.1.trans same,old.2.trans (not_congr same)⟩

end Yulang.G21OriginalKind535
