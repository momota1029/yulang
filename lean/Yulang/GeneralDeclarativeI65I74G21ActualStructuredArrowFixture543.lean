import Yulang.GeneralDeclarativeI65I74G21StructuredValueUnionQuery543
import Yulang.GeneralDeclarativeI65I74G21ActualRetainedValueFixture543

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom)
open Core.PresenceGeneration (RowTerm)

def realNestedSourceArrowAtom543 : Atom Nat :=
  .tyLe
    (.pair (.base .unit) (.arrow (.var 15) (.var 5) (.base .int) (.var 7)))
    (.pair (.base .unit) (.arrow (.base .int) (.var 13) (.base .int) (.join (.var 11) (.var 19))))

def realStructuredArrowSource543 : State := stateWithOriginalRows539 [realNestedSourceArrowAtom543]
def realStructuredKeptAtom543 : Atom Nat := .tyLe (.base .int) (.var 15)
def realStructuredRowAtoms543 : List UnionRowConstraint541 :=
  [(.var 13,.var 5),(.var 7,.join (.var 11) (.var 19))]

theorem nested_actual_source_arrow_decomposes_to_the_correct_effect_polarities_and_retains_the_value_check543 :
    compileStructuredUnionFrame543 realStructuredArrowSource543 =
      some (realStructuredRowAtoms543,[realStructuredKeptAtom543]) := rfl

theorem real_structured_native_seed_checks_the_contravariant_value_obligation543 :
    Fits (retainedValueSeedFrame543 realStructuredArrowSource543 [realStructuredKeptAtom543])
      nativeOnlyAliasSeed543 := by
  have observed := actual_recursive_literal_fixture_checks_all_retained_native_seed_requirements543
  refine ⟨⟨⟨⟨?_,observed.1.1.1.2⟩,observed.1.1.2⟩,?_⟩,observed.2⟩
  · intro atom member
    change atom ∈ [realStructuredKeptAtom543] at member
    obtain rfl := List.mem_singleton.mp member
    change CommonNominalFullCarrier.Subtype (.base .int) (.base .int)
    exact CommonNominalFullCarrier.subtype_refl _
  · intro _ impossible
    cases impossible

theorem original_nested_arrow_source_invokes_both_correct_model_directions543 :
    queryRetainedValueUnion543 realStructuredArrowSource543 (.var 13) (.var 5) = none ∧
    queryStructuredUnion543 realStructuredArrowSource543 (.var 13) (.var 5) = some true ∧
    queryStructuredUnion543 realStructuredArrowSource543 (.var 5) (.var 13) = some false ∧
    queryStructuredUnion543 realStructuredArrowSource543 (.var 7) (.join (.var 11) (.var 19)) = some true ∧
    queryStructuredUnion543 realStructuredArrowSource543 (.var 7) (.var 11) = some false := by decide

theorem actual_structured_arrow_source_countermodel_keeps_checked_original_value_and_row_obligations543 :
    ∃ m, Fits realStructuredArrowSource543 m ∧ (m.assignment 15).1 = .base .int ∧
      m.nativeSyntax = nativeOnlyAliasSeed543.nativeSyntax ∧
      ¬ Common.rowLe (m.assignment 7).2 (m.assignment 11).2 := by
  have read := nested_actual_source_arrow_decomposes_to_the_correct_effect_polarities_and_retains_the_value_check543
  obtain ⟨m,found⟩ := every_false_structured_row_query_materializes_a_model543
    (seed := nativeOnlyAliasSeed543) read original_nested_arrow_source_invokes_both_correct_model_directions543.2.2.2.2
  obtain ⟨fits,bad,values,nativeEq⟩ := materialized_structured_row_witness_is_a_genuine_original_counterfit543
    read real_structured_native_seed_checks_the_contravariant_value_obligation543 found
  exact ⟨m,fits,values 15,nativeEq,bad⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
