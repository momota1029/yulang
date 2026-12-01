import Yulang.GeneralDeclarativeI65I74G21FirstAnchorUnionQuery544
import Yulang.GeneralDeclarativeI65I74G21ActualMixedVisibleFixture544

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 17000
set_option maxHeartbeats 8000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (Fits)
open Core.PresenceGeneration (RowTerm)

def firstAnchoredFixtureVisibleRows544 : FullUnionViewPairs542 :=
  let a : RowTerm Nat := .var 5
  let b : RowTerm Nat := .join (.var 5) (.var 13)
  let c : RowTerm Nat := .var 7
  let d : RowTerm Nat := .join (.var 7) (.var 11)
  let e : RowTerm Nat := .var 27
  let f : RowTerm Nat := .join (.var 27) (.var 29)
  [(e,e),(a,b),(c,d),(e,f)]

def firstAnchoredFixtureValueRows544 : VisibleValuePairs544 := [(.var 15,.base .int)]

theorem first_written_anchor_keeps_one_effect_equality_and_one_real_value_obligation_per_needed_link544 :
    compileFirstAnchorUnionFrame544 (realMixedOriginalFrame544 (.var 15) (.base .int)) =
      some (unionPairInclusions542 firstAnchoredFixtureVisibleRows544,[actualRetainedSourceAtom543],
        firstAnchoredFixtureValueRows544) := rfl

theorem the_real_first_anchor_seed_checks_the_unique_visible_value_link544 :
    MixedVisibleSeed544 (realMixedOriginalFrame544 (.var 15) (.base .int)) [actualRetainedSourceAtom543]
      firstAnchoredFixtureValueRows544 nativeOnlyAliasSeed543 := by
  apply And.intro actual_original_native_seed_checks_the_real_retained_value_atom543
  intro q h
  change q ∈ [(.var 15,.base .int)] at h
  obtain rfl := List.mem_singleton.mp h
  rfl

theorem real_first_anchor_and_pairwise_lowering_have_the_same_actual_row_query_signs_and_a_fitting_countermodel544 :
    queryFirstAnchorUnion544 (realMixedOriginalFrame544 (.var 15) (.base .int)) (.var 11) (.var 7) = some true ∧
    queryFirstAnchorUnion544 (realMixedOriginalFrame544 (.var 15) (.base .int)) (.var 7) (.var 11) = some false ∧
    ∃ m, Fits (realMixedOriginalFrame544 (.var 15) (.base .int)) m ∧
      m.nativeSyntax = nativeOnlyAliasSeed543.nativeSyntax ∧
      ¬ Common.rowLe (m.assignment 7).2 (m.assignment 11).2 := by
  have read := first_written_anchor_keeps_one_effect_equality_and_one_real_value_obligation_per_needed_link544
  have no : queryFirstAnchorUnion544 (realMixedOriginalFrame544 (.var 15) (.base .int))
      (.var 7) (.var 11) = some false := by decide
  obtain ⟨m,found⟩ := every_false_first_anchor_row_query_materializes_a_model544 (seed := nativeOnlyAliasSeed543) read no
  obtain ⟨fit,failed,_,nativeEq⟩ := materialized_first_anchor_row_witness_is_a_genuine_original_counterfit544 read
    the_real_first_anchor_seed_checks_the_unique_visible_value_link544 found
  exact ⟨by decide,no,m,fit,nativeEq,failed⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
