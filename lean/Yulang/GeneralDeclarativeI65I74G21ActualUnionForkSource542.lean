import Yulang.GeneralDeclarativeI65I74G21ActualOriginalUnionFrame542
import Yulang.GeneralDeclarativeI65I74G21UnionForkTwoOccurrences542
import Yulang.GeneralDeclarativeI65I74G21PureRowOriginalLift539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (RowTerm)

def originalUnionForkState542 : State :=
  stateWithOriginalRows539 (unionForkWrittenPremise542.map sourceUnionAtom542)

def originalUnionForkSeed542 : Model :=
  sameFixtureValueWithRows539 (fun _ => Common.rowEmpty)

theorem original_union_fork_has_an_actual_seed_preserving_recursive_native_syntax542 :
    Fits originalUnionForkState542 originalUnionForkSeed542 := by
  have previous := mixed_recursive_source_state_has_an_actual_regular_fitted_model537
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro atom mem
    change atom ∈ [sourceUnionAtom542 (.var 0,.join (.var 1) (.var 2))] at mem
    obtain rfl := List.mem_singleton.mp mem
    change Common.rowLe Common.rowEmpty (Common.rowJoin Common.rowEmpty Common.rowEmpty)
    exact Common.rowEmpty_le _
  · intro _ impossible
    cases impossible
  · intro eq mem
    exact previous.1.1.2 eq mem
  · intro _ impossible
    cases impossible
  · exact previous.2

theorem original_recursive_source_reads_the_unchanged_union_atom542 :
    compileOriginalFullUnionFrame542 originalUnionForkState542 = some unionForkWrittenPremise542 := rfl

theorem one_old_full_fit_of_the_actual_recursive_source_has_both_union_counterexamples542 :
    ∃ m, Fits originalUnionForkState542 m ∧
      ¬ Common.rowLe (writtenRowInModel542 m (.var 0)) (writtenRowInModel542 m (.var 1)) ∧
      ¬ Common.rowLe (writtenRowInModel542 m (.var 0)) (writtenRowInModel542 m (.var 2)) ∧
      (∀ n, (m.assignment n).1 = (originalUnionForkSeed542.assignment n).1) ∧
      m.nativeSyntax = originalUnionForkSeed542.nativeSyntax := by
  obtain ⟨got,valid,refute1,refute2⟩ := one_fit_of_the_written_union_fork_refutes_both_arms542
  let actual := restoreFullUnionFrameModel542 originalUnionForkState542 originalUnionForkSeed542 got
  exact ⟨actual,any_fitting_union_assignment_lifts_to_original_full_fit_with_an_old_seed542
    original_recursive_source_reads_the_unchanged_union_atom542
    original_union_fork_has_an_actual_seed_preserving_recursive_native_syntax542 valid,
    refute1,refute2,fun _ => rfl,rfl⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
