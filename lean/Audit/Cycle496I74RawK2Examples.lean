import Yulang.GeneralDeclarativeI65I74RawStructuralCycle496
import Yulang.GeneralDeclarativeI65I74OriginalWhereReport496

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table)
open GeneralDeclarativeGraphRows321 (observed)
open GeneralDeclarativeK2Alias321 (AliasCycle)

def aliasThenCycleRows496 (returns : Bool) : GeneralDeclarativeHead320.State :=
  ⟨⟨[.tyLe (.var 0) (.var 20)],[(20,0)]⟩,
    [⟨20,.variant 5 (.variable 33)⟩,
      ⟨33,.variable 44⟩,⟨44,.nominal 90 [.variable (if returns then 20 else 44)]⟩]⟩

theorem an_actual_aliased_return_is_a_cycle_but_an_off_root_cycle_is_not496 :
    checkRawSiteCycle496 (aliasThenCycleRows496 true) 0 = true ∧
    checkRawSiteCycle496 (aliasThenCycleRows496 false) 0 = false ∧
    checkRawSiteCycle496 (aliasThenCycleRows496 false) 33 = true := by decide +kernel

theorem real_raw_scc_uses_one_structural_step_at_least496 :
    let onlyAliases : GeneralDeclarativeHead320.State :=
      ⟨⟨[],[]⟩,[⟨0,.variable 21⟩,⟨21,.variable 0⟩]⟩
    checkRawSiteCycle496 onlyAliases 0 = false ∧
    checkRawSiteCycle496 onlyAliases 21 = false := by decide +kernel

def duplicateOuterLabelRows496 (duplicate : Bool) : GeneralDeclarativeHead320.State :=
  let inner := .record (if duplicate then 4 else 5) (.variable 0) (.primitive .emptyRecord [])
  ⟨⟨[],[]⟩,[⟨0,.record 4 (.variable 7) inner⟩]⟩

theorem raw_k2_uses_the_original_decoder_and_does_not_revive_shadowed_descent496 :
    checkRawSiteCycle496 (duplicateOuterLabelRows496 true) 0 = false ∧
    checkRawSiteCycle496 (duplicateOuterLabelRows496 false) 0 = true ∧
    checkRawSiteCycle496 ⟨⟨[],[]⟩,[openRow 0 4 0 7]⟩ 0 = false := by decide +kernel

theorem an_unreleased_raw_recursive_row_keeps_k2_priority496 :
    let s := aliasThenCycleRows496 true
    let absent : Table := ⟨[],[(⟨20,.variant 5 (.variable 33)⟩,77)],[]⟩
    checkProjectedConstructor496 s absent 0 = false ∧
    checkRawSiteCycle496 s 0 = true ∧ AliasCycle s (observed s) 0 := by
  dsimp only
  exact ⟨by decide +kernel,by decide +kernel,
    (check_raw_site_cycle_exact496 _ _).mp (by decide +kernel)⟩

#print axioms an_actual_aliased_return_is_a_cycle_but_an_off_root_cycle_is_not496
#print axioms real_raw_scc_uses_one_structural_step_at_least496
#print axioms raw_k2_uses_the_original_decoder_and_does_not_revive_shadowed_descent496
#print axioms an_unreleased_raw_recursive_row_keeps_k2_priority496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
