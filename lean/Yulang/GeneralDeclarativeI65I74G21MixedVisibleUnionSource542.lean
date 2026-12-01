import Yulang.GeneralDeclarativeI65I74G21ActualUnionForkSource542

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value)

def actualMixedUnionLeft542 : AuthoredNominal :=
  ⟨51,31,9,[.value (.base .int),.row (.var 5)]⟩

def actualMixedUnionRight542 : AuthoredNominal :=
  ⟨51,31,9,[.value (.base .int),.row (.join (.var 13) (.var 5))]⟩

def actualMixedVisibleUnionSource542 : State :=
  {stateWithOriginalRows539 [] with current :=
    {(stateWithOriginalRows539 []).current with visible :=
      [actualMixedUnionLeft542,actualMixedUnionRight542]}}

def actualMixedVisibleUnionValue542 : Value := ⟨31,9,[.inl (.base .int),.inr Common.rowEmpty]⟩

def actualMixedVisibleUnionSeed542 : Model :=
  {originalUnionForkSeed542 with authoredValues :=
    fun addr => if addr = 51 then (Option.some actualMixedVisibleUnionValue542) else Option.none}

theorem actual_mixed_join_views_have_a_real_recursive_seed542 :
    Fits actualMixedVisibleUnionSource542 actualMixedVisibleUnionSeed542 := by
  have initial := original_union_fork_has_an_actual_seed_preserving_recursive_native_syntax542
  refine ⟨⟨⟨⟨?_ ,initial.1.1.1.2⟩,initial.1.1.2⟩,?_⟩,initial.2⟩
  · intro a h
    cases h
  · intro v hit
    change v ∈ [actualMixedUnionLeft542,actualMixedUnionRight542] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact ⟨actualMixedVisibleUnionValue542,rfl,rfl,rfl,rfl⟩
    · refine ⟨actualMixedVisibleUnionValue542,rfl,rfl,rfl,?_⟩
      have eq : Common.rowEmpty = Common.rowJoin Common.rowEmpty Common.rowEmpty := by
        apply funext
        intro x
        apply propext
        exact ⟨Or.inr,fun h => h.elim id id⟩
      change ([.inl (.base .int),.inr Common.rowEmpty] : List CommonNominalFullCarrier.Argument) =
        [.inl (.base .int),.inr (Common.rowJoin Common.rowEmpty Common.rowEmpty)]
      exact congrArg (fun r => ([.inl (.base .int),.inr r] : List CommonNominalFullCarrier.Argument)) eq

theorem arbitrary_join_visible_correlation_is_read_as_one_direction_only542 :
    queryOriginalFullUnion542 actualMixedVisibleUnionSource542 (.var 13) (.var 5) = some true ∧
    queryOriginalFullUnion542 actualMixedVisibleUnionSource542 (.var 5) (.var 13) = some false := by
  decide

theorem mixed_visible_join_reverse_failure_is_a_genuine_old_counterfit542 :
    ∃ m, Fits actualMixedVisibleUnionSource542 m ∧
      ¬ Common.rowLe (m.assignment 5).2 (m.assignment 13).2 := by
  obtain ⟨m,fit,bad,_,_⟩ := a_false_compiled_source_row_query_reconstructs_a_genuine_original_counterfit542
    actual_mixed_join_views_have_a_real_recursive_seed542
    arbitrary_join_visible_correlation_is_read_as_one_direction_only542.2
  exact ⟨m,fit,bad⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
