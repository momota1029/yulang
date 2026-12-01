import Yulang.GeneralDeclarativeI65I74G21NativeSeedUnionQuery543
import Yulang.GeneralDeclarativeI65I74G21ActualUnionForkSource542

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open PresenceNormalForm (Atom)

def aliasNativeOnlyViewLeft543 : AuthoredNominal :=
  ⟨51,31,9,[.value (.required 19 (.base .int)),.row (.var 5)]⟩

def aliasNativeOnlyViewRight543 : AuthoredNominal :=
  ⟨51,31,9,[.value (.record 19 (.base .int) .emptyRecord),.row (.join (.var 5) (.var 13))]⟩

def sourceWithCheckedRequiredAlias543 : State :=
  let base := stateWithOriginalRows539 [Atom.tyLe (.required 19 (.base .int)) (.record 19 (.base .int) .emptyRecord)]
  {base with current := {base.current with visible := [aliasNativeOnlyViewLeft543,aliasNativeOnlyViewRight543]}}

def nativeOnlyAliasSeed543 : Model :=
  {originalUnionForkSeed542 with authoredValues := fun _ => none}

theorem actual_recursive_literal_fixture_checks_all_retained_native_seed_requirements543 :
    Fits (nativeSeedFrame543 sourceWithCheckedRequiredAlias543) nativeOnlyAliasSeed543 := by
  have initial := original_union_fork_has_an_actual_seed_preserving_recursive_native_syntax542
  refine ⟨⟨⟨⟨?_,initial.1.1.1.2⟩,initial.1.1.2⟩,?_⟩,initial.2⟩
  · intro _ no
    cases no
  · intro _ no
    cases no

theorem the_actual_alias_seed_is_not_itself_a_full_fit_of_the_original_source543 :
    ¬ Fits sourceWithCheckedRequiredAlias543 nativeOnlyAliasSeed543 := by
  intro yes
  have seen := yes.1.2 aliasNativeOnlyViewLeft543 (List.Mem.head _)
  obtain ⟨v,found,_,_,_⟩ := seen
  change none = some v at found
  cases found

theorem actual_required_alias_with_a_two_name_union_has_both_expected_query_signs543 :
    queryOriginalFullUnion542 sourceWithCheckedRequiredAlias543 (.var 13) (.var 5) = none ∧
    queryNativeUnion543 sourceWithCheckedRequiredAlias543 (.var 13) (.var 5) = some true ∧
    queryNativeUnion543 sourceWithCheckedRequiredAlias543 (.var 5) (.var 13) = some false := by
  decide

theorem native_only_seed_gives_an_actual_alias_source_counterfit_without_changing_native_syntax543 :
    ∃ m, Fits sourceWithCheckedRequiredAlias543 m ∧
      ¬ Common.rowLe (m.assignment 5).2 (m.assignment 13).2 ∧
      (∀ n, (m.assignment n).1 = (nativeOnlyAliasSeed543.assignment n).1) ∧
      m.nativeSyntax = nativeOnlyAliasSeed543.nativeSyntax :=
  verified_native_union_failure_reconstructs_a_genuine_original_counterfit543
    actual_recursive_literal_fixture_checks_all_retained_native_seed_requirements543
    actual_required_alias_with_a_two_name_union_has_both_expected_query_signs543.2.2

end Yulang.G21OriginalKind535.Actual.Cyclic537
