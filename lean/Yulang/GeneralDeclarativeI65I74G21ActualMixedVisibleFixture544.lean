import Yulang.GeneralDeclarativeI65I74G21ActualNestedVisibleFixture544
import Yulang.GeneralDeclarativeI65I74G21MixedVisibleUnionQuery544

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Fits)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open Core.PresenceGeneration (TyTerm RowTerm)

def mixedSeedPayload544 (input : TyTerm Nat) (incoming outgoing : RowTerm Nat) : TyTerm Nat :=
  .pair (.base .unit) (.variant 61 (.arrow input incoming (.base .int) outgoing))

def mixedSeedLeft544 (input : TyTerm Nat) : AuthoredNominal :=
  ⟨51,31,9,[.value (.required 19 (mixedSeedPayload544 input (.var 5) (.var 7))),.row (.var 27)]⟩

def mixedSeedRight544 (input : TyTerm Nat) : AuthoredNominal :=
  ⟨51,31,9,[.value (.record 19 (mixedSeedPayload544 input (.join (.var 5) (.var 13))
    (.join (.var 7) (.var 11))) .emptyRecord),.row (.join (.var 27) (.var 29))]⟩

def realMixedOriginalFrame544 (input other : TyTerm Nat) : State :=
  let base := originalSourceWithRealRetainedAtom543
  {base with current := {base.current with visible := [mixedSeedLeft544 input,mixedSeedRight544 other]}}

def actualVisibleLeafObligations544 (a b : TyTerm Nat) : VisibleValuePairs544 := [(a,b),(b,a)]

theorem unequal_written_value_leaf_is_retained_with_the_original_rows544 :
    compileMixedVisibleUnionFrame544 (realMixedOriginalFrame544 (.var 15) (.base .int)) =
      some (unionPairInclusions542 mixedRequiredVisiblePairs544,[actualRetainedSourceAtom543],
        actualVisibleLeafObligations544 (.var 15) (.base .int)) ∧
    compileNestedVisibleUnionFrame544 (realMixedOriginalFrame544 (.var 15) (.base .int)) = none :=
  ⟨rfl,rfl⟩

theorem actual_recursive_seed_checks_the_real_visible_equality_separately_from_ordinary_subtyping544 :
    MixedVisibleSeed544 (realMixedOriginalFrame544 (.var 15) (.base .int)) [actualRetainedSourceAtom543]
      (actualVisibleLeafObligations544 (.var 15) (.base .int)) nativeOnlyAliasSeed543 := by
  refine ⟨actual_original_native_seed_checks_the_real_retained_value_atom543,?_⟩
  intro x h
  change x ∈ [(.var 15,.base .int),(.base .int,.var 15)] at h
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  · obtain rfl := List.mem_singleton.mp h
    rfl

theorem real_mixed_visible_equality_yields_forced_rows_and_valid_original_counterfit544 :
    queryMixedVisibleUnion544 (realMixedOriginalFrame544 (.var 15) (.base .int)) (.var 11) (.var 7) = some true ∧
    ∃ m, Fits (realMixedOriginalFrame544 (.var 15) (.base .int)) m ∧
      (m.assignment 15).1 = .base .int ∧ m.nativeSyntax = nativeOnlyAliasSeed543.nativeSyntax ∧
      ¬ Common.rowLe (m.assignment 7).2 (m.assignment 11).2 := by
  have read := unequal_written_value_leaf_is_retained_with_the_original_rows544.1
  have no : queryMixedVisibleUnion544 (realMixedOriginalFrame544 (.var 15) (.base .int))
      (.var 7) (.var 11) = some false := by decide
  obtain ⟨m,found⟩ := every_false_mixed_visible_row_query_materializes_a_model544 (seed := nativeOnlyAliasSeed543) read no
  obtain ⟨fit,failed,values,nativeEq⟩ := materialized_mixed_visible_row_witness_is_a_genuine_original_counterfit544 read
    actual_recursive_seed_checks_the_real_visible_equality_separately_from_ordinary_subtyping544 found
  exact ⟨by decide,m,fit,values 15,nativeEq,failed⟩

theorem contradictory_actual_visible_values_are_retained_and_prevent_any_original_fit544 :
    compileMixedVisibleUnionFrame544 (realMixedOriginalFrame544 (.base .int) (.base .unit)) =
      some (unionPairInclusions542 mixedRequiredVisiblePairs544,[actualRetainedSourceAtom543],
        actualVisibleLeafObligations544 (.base .int) (.base .unit)) ∧
    queryMixedVisibleUnion544 (realMixedOriginalFrame544 (.base .int) (.base .unit))
      (.var 7) (.var 11) = some false ∧
    ¬ ∃ m, Fits (realMixedOriginalFrame544 (.base .int) (.base .unit)) m := by
  have read : compileMixedVisibleUnionFrame544 (realMixedOriginalFrame544 (.base .int) (.base .unit)) =
      some (unionPairInclusions542 mixedRequiredVisiblePairs544,[actualRetainedSourceAtom543],
        actualVisibleLeafObligations544 (.base .int) (.base .unit)) := rfl
  refine ⟨read,by decide,?_⟩
  rintro ⟨m,fit⟩
  have hold := (every_original_fit_yields_a_seed_with_real_visible_equations_and_the_exact_row_slice544 read fit).1.2
  have wrong := hold _ (List.Mem.head _)
  change (CommonNominalSyntax.Layer.base .int : CommonNominalFullCarrier.Ty) = .base .unit at wrong
  cases wrong

end Yulang.G21OriginalKind535.Actual.Cyclic537
