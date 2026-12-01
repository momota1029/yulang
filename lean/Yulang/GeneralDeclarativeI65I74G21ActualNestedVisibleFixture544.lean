import Yulang.GeneralDeclarativeI65I74G21NestedVisibleUnionQuery544
import Yulang.GeneralDeclarativeI65I74G21LatticeValueUnionQuery543
import Yulang.GeneralDeclarativeI65I74G21ActualRetainedValueFixture543

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Fits)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open Core.PresenceGeneration (TyTerm RowTerm)

def nestedVisiblePayload544 (incoming outgoing : RowTerm Nat) : TyTerm Nat :=
  .pair (.base .unit) (.variant 61 (.arrow (.var 15) incoming (.base .int) outgoing))

def nestedVisibleLeft544 : AuthoredNominal :=
  ⟨51,31,9,[.value (.required 19 (nestedVisiblePayload544 (.var 5) (.var 7))),.row (.var 27)]⟩

def nestedVisibleRight544 : AuthoredNominal :=
  ⟨51,31,9,[.value (.record 19 (nestedVisiblePayload544 (.join (.var 5) (.var 13))
    (.join (.var 7) (.var 11))) .emptyRecord),.row (.join (.var 27) (.var 29))]⟩

def originalNestedArrowViews544 : State :=
  let base := originalSourceWithRealRetainedAtom543
  {base with current := {base.current with visible := [nestedVisibleLeft544,nestedVisibleRight544]}}

def mixedRequiredVisiblePairs544 : FullUnionViewPairs542 :=
  let a : RowTerm Nat := .var 5
  let b : RowTerm Nat := .join (.var 5) (.var 13)
  let c : RowTerm Nat := .var 7
  let d : RowTerm Nat := .join (.var 7) (.var 11)
  let e : RowTerm Nat := .var 27
  let f : RowTerm Nat := .join (.var 27) (.var 29)
  [(e,e),(a,b),(c,d),(e,f),(b,a),(d,c),(f,e),(f,f)]

theorem actual_required_variant_nested_arrow_frame_compiles_the_two_equal_effect_slots_and_retains_real_values544 :
    compileNestedVisibleUnionFrame544 originalNestedArrowViews544 =
      some (unionPairInclusions542 mixedRequiredVisiblePairs544,[actualRetainedSourceAtom543]) := rfl

theorem actual_nested_required_seed_keeps_the_original_real_value_check544 :
    Fits (retainedValueSeedFrame543 originalNestedArrowViews544 [actualRetainedSourceAtom543])
      nativeOnlyAliasSeed543 :=
  actual_original_native_seed_checks_the_real_retained_value_atom543

theorem actual_nested_equality_accepts_the_previous_frame_boundary_and_checks_both_row_signs544 :
    queryLatticeUnion543 originalNestedArrowViews544 (.var 11) (.var 7) = none ∧
    queryNestedVisibleUnion544 originalNestedArrowViews544 (.var 13) (.var 5) = some true ∧
    queryNestedVisibleUnion544 originalNestedArrowViews544 (.var 11) (.var 7) = some true ∧
    queryNestedVisibleUnion544 originalNestedArrowViews544 (.var 29) (.var 27) = some true ∧
    queryNestedVisibleUnion544 originalNestedArrowViews544 (.var 7) (.var 11) = some false := by decide

theorem actual_nested_visible_frame_has_an_original_counterfit_preserving_recursive_native_syntax544 :
    ∃ m, Fits originalNestedArrowViews544 m ∧
      AuthoredViewAgreement540 m.assignment originalNestedArrowViews544.current.visible ∧
      (m.assignment 15).1 = .base .int ∧ m.nativeSyntax = nativeOnlyAliasSeed543.nativeSyntax ∧
      ¬ Common.rowLe (m.assignment 7).2 (m.assignment 11).2 := by
  have checked := actual_required_variant_nested_arrow_frame_compiles_the_two_equal_effect_slots_and_retains_real_values544
  obtain ⟨m,found⟩ := every_false_nested_visible_row_query_materializes_a_model544
    (seed := nativeOnlyAliasSeed543) checked
    actual_nested_equality_accepts_the_previous_frame_boundary_and_checks_both_row_signs544.2.2.2.2
  obtain ⟨fit,fail,vals,nativeEq⟩ := materialized_nested_visible_row_witness_is_a_genuine_original_counterfit544
    checked actual_nested_required_seed_keeps_the_original_real_value_check544 found
  exact ⟨m,fit,an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues fit.1.2,
    vals 15,nativeEq,fail⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
