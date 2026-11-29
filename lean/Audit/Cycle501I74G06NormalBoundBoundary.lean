import Yulang.GeneralDeclarativeI65I74G06FiniteOwnerRoute501

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Knows)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support)
open OpenTail414 (intRow checkProjectedConstructor496 check_projected_constructor_exact496)

private def heldLink501 : Equation := ⟨9,.variable 2⟩

private def boundaryOrdinary501 (hasIndependentBounds : Bool) : GeneralDeclarativeHead320.State :=
  ⟨⟨if hasIndependentBounds then [.tyLe (.var 2) (.var 9),.tyLe (.var 9) (.var 2)] else [],[]⟩,
   [heldLink501,intRow 9]⟩

private def strictlyUnreleasedTable501 : Table :=
  ⟨[intRow 9],[(heldLink501,77)],[]⟩

private def physicallyAttached501 (hasBounds : Bool) :
    Attached (boundaryOrdinary501 hasBounds) strictlyUnreleasedTable501 := by
  constructor
  · intro row visibleInText
    change row ∈ [intRow 9] at visibleInText
    exact List.mem_cons_of_mem _ visibleInText
  · intro pair present
    have identity : pair = (heldLink501,77) := List.mem_singleton.mp present
    cases identity
    exact List.mem_cons_self

theorem fixed_normal_bounds_and_backed_equation_rows_are_distinct_authorities501 :
    heldLink501 ∉ GeneralDeclarativeWitnessOrigins350.visible strictlyUnreleasedTable501 ∧
    checkProjectedConstructor496 (boundaryOrdinary501 false) strictlyUnreleasedTable501 2 = false ∧
    checkProjectedConstructor496 (boundaryOrdinary501 true) strictlyUnreleasedTable501 2 = true :=
  by decide +kernel

theorem existing_mutual_normal_bounds_allow_a_zero_completion_route_to_an_authored_constructor501 :
    G06OwnerKnowledge501 (boundaryOrdinary501 true)
      (support (physicallyAttached501 true)).derivesFrom 2 (.primitive (.scalar .int) 0) [] := by
  refine ⟨intRow 9,.source,[],List.mem_cons_self,.bounds (.constraint ?_) (.constraint ?_),rfl,rfl⟩
  all_goals decide +kernel

theorem without_those_normal_bounds_the_unreleased_equation_cannot_supply_lower_knowledge501 :
    ∀ tag, ¬ Knows (restriction (support (physicallyAttached501 false))) 2 tag := by
  intro tag known
  have yes := (check_projected_constructor_exact496 (physicallyAttached501 false) 2).mpr ⟨tag,known⟩
  rw [fixed_normal_bounds_and_backed_equation_rows_are_distinct_authorities501.2.1] at yes
  contradiction

#print axioms fixed_normal_bounds_and_backed_equation_rows_are_distinct_authorities501
#print axioms existing_mutual_normal_bounds_allow_a_zero_completion_route_to_an_authored_constructor501
#print axioms without_those_normal_bounds_the_unreleased_equation_cannot_supply_lower_knowledge501

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
