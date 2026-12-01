import Yulang.GeneralDeclarativeI65I74G21LatticeValueUnionQuery543
import Yulang.GeneralDeclarativeI65I74G21ActualStructuredArrowFixture543

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Fits)
open PresenceNormalForm (Atom)
open Core.PresenceGeneration (TyTerm RowTerm)

def sourceLatticeArrow543 (n : Nat) : TyTerm Nat :=
  .arrow (.var 15) .empty (.base .int) (.var n)

def targetLatticeArrow543 (n : Nat) : TyTerm Nat :=
  .arrow (.base .int) .empty (.base .int) (.var n)

def sourceLatticeCheck543 : Atom Nat :=
  .tyLe (.union (sourceLatticeArrow543 7) (sourceLatticeArrow543 13))
    (.inter (targetLatticeArrow543 11) (targetLatticeArrow543 19))

def realLatticeSource543 : State := stateWithOriginalRows539 [sourceLatticeCheck543]

def realLatticeRows543 : List UnionRowConstraint541 :=
  [(.empty,.empty),(.var 7,.var 11),(.empty,.empty),(.var 7,.var 19),
    (.empty,.empty),(.var 13,.var 11),(.empty,.empty),(.var 13,.var 19)]

def realLatticeKept543 : List (Atom Nat) :=
  List.replicate 4 realStructuredKeptAtom543

theorem the_original_lattice_fixture_compiles_all_four_arrow_conditions_without_erasing_values543 :
    compileLatticeUnionFrame543 realLatticeSource543 = some (realLatticeRows543,realLatticeKept543) := rfl

theorem the_old_frame_rejects_the_lattice_input_and_the_new_query_accepts_four_directions_only_as_below543 :
    queryStructuredUnion543 realLatticeSource543 (.var 7) (.var 11) = none ∧
    queryLatticeUnion543 realLatticeSource543 (.var 7) (.var 11) = some true ∧
    queryLatticeUnion543 realLatticeSource543 (.var 7) (.var 19) = some true ∧
    queryLatticeUnion543 realLatticeSource543 (.var 13) (.var 11) = some true ∧
    queryLatticeUnion543 realLatticeSource543 (.var 13) (.var 19) = some true ∧
    queryLatticeUnion543 realLatticeSource543 (.var 11) (.var 7) = some false := by decide

theorem the_lattice_original_seed_checks_every_retained_value_obligation543 :
    Fits (retainedValueSeedFrame543 realLatticeSource543 realLatticeKept543) nativeOnlyAliasSeed543 := by
  have observed := actual_recursive_literal_fixture_checks_all_retained_native_seed_requirements543
  refine ⟨⟨⟨⟨?_,observed.1.1.1.2⟩,observed.1.1.2⟩,?_⟩,observed.2⟩
  · intro atom member
    change atom ∈ List.replicate 4 realStructuredKeptAtom543 at member
    have eq : atom = realStructuredKeptAtom543 := ((List.mem_replicate.mp member).2)
    subst atom
    change CommonNominalFullCarrier.Subtype (.base .int) (.base .int)
    exact CommonNominalFullCarrier.subtype_refl _
  · intro _ impossible
    cases impossible

theorem the_reverse_lattice_query_has_a_counterfit_with_native_syntax_and_all_original_obligations543 :
    ∃ m, Fits realLatticeSource543 m ∧ (m.assignment 15).1 = .base .int ∧
      m.nativeSyntax = nativeOnlyAliasSeed543.nativeSyntax ∧
      ¬ Common.rowLe (m.assignment 11).2 (m.assignment 7).2 := by
  have read := the_original_lattice_fixture_compiles_all_four_arrow_conditions_without_erasing_values543
  obtain ⟨m,found⟩ := every_false_lattice_row_query_materializes_a_model543
    (seed := nativeOnlyAliasSeed543) read
    the_old_frame_rejects_the_lattice_input_and_the_new_query_accepts_four_directions_only_as_below543.2.2.2.2.2
  obtain ⟨fits,bad,values,nativeEq⟩ := materialized_lattice_row_witness_is_a_genuine_original_counterfit543
    read the_lattice_original_seed_checks_every_retained_value_obligation543 found
  exact ⟨m,fits,values 15,nativeEq,bad⟩

def unsplitEffectfulRightJoin543 : Atom Nat :=
  .tyLe (sourceLatticeArrow543 7) (.union (targetLatticeArrow543 11) (targetLatticeArrow543 19))

theorem the_compiler_does_not_turn_a_general_effectful_right_join_into_a_conjunction543 :
    queryLatticeUnion543 (stateWithOriginalRows539 [unsplitEffectfulRightJoin543])
      (.var 7) (.var 11) = none := rfl

end Yulang.G21OriginalKind535.Actual.Cyclic537
