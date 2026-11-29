import Yulang.GeneralDeclarativeI65I74ComputedUnknownReceipt496

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table)
open GeneralDeclarativeWitnessOrigins350 (Attached support)

def projectedConstructor496 : Equation := ⟨80,.primitive .emptyRecord []⟩
def projectedExplicitAlias496 : Equation := ⟨70,.variable 80⟩
def projectedJoin496 : Equation := ⟨10,.join (.variable 10) (.variable 10)⟩
def projectedProblem496 (reversed : Bool) : GeneralDeclarativeHead320.State :=
  ⟨⟨[.tyLe (.var 10) (.var 40)],[(40,70)] ++ (if reversed then [(70,10)] else [])⟩,
    [projectedExplicitAlias496,projectedConstructor496,projectedJoin496]⟩

def projectedTable496 (owners : List Nat) (authored : Bool := false) : Table :=
  ⟨projectedJoin496 :: (if authored then [projectedExplicitAlias496] else []),
    [(projectedExplicitAlias496,77),(projectedConstructor496,88)],owners⟩

theorem transitive_mutual_bounds_and_actual_link_release_are_both_needed496 :
    checkProjectedConstructor496 (projectedProblem496 false) (projectedTable496 [77,88]) 10 = false ∧
    checkProjectedConstructor496 (projectedProblem496 true) (projectedTable496 [77,88]) 10 = true ∧
    checkProjectedConstructor496 (projectedProblem496 true) (projectedTable496 [88]) 10 = false ∧
    checkProjectedConstructor496 (projectedProblem496 true) (projectedTable496 [77]) 10 = false ∧
    checkProjectedConstructor496 (projectedProblem496 true) (projectedTable496 [88,890]) 10 = false ∧
    checkProjectedConstructor496 (projectedProblem496 true) (projectedTable496 [88] true) 10 = true := by
  decide +kernel

theorem finite_unknown_receipt_agrees_with_computation_when_ordinary_rows_are_not_yet_visible496 :
    let s := projectedProblem496 true
    let t0 := projectedTable496 [88]
    let t1 := projectedTable496 [77,88]
    checkFiniteProjectedUnknown496 s t0 10 (computeProjectedUnknown496 s t0 10) = true ∧
    checkFiniteProjectedUnknown496 s t1 10 (computeProjectedUnknown496 s t0 10) = false ∧
    checkFiniteProjectedUnknown496 s t1 10 (computeProjectedUnknown496 s t1 10) = false ∧
    checkFiniteProjectedUnknown496 s t0 1000000007 (computeProjectedUnknown496 s t0 1000000007) = true := by
  decide +kernel

theorem an_unclosed_bound_table_cannot_hide_a_transitive_mutual_alias496 :
    let s := projectedProblem496 true
    let t := projectedTable496 [77,88]
    checkFiniteProjectedUnknown496 s t 10 ⟨[(10,40),(40,70),(70,10)],[10]⟩ = false := by
  decide +kernel

theorem one_visible_constructor_can_be_read_reflexively_outside_all_alias_endpoints496 :
    checkProjectedConstructor496 (projectedProblem496 false) (projectedTable496 [88]) 80 = true ∧
      checkProjectedConstructor496 (projectedProblem496 false) (projectedTable496 [88]) 40 = false := by
  decide +kernel

#print axioms transitive_mutual_bounds_and_actual_link_release_are_both_needed496
#print axioms finite_unknown_receipt_agrees_with_computation_when_ordinary_rows_are_not_yet_visible496
#print axioms an_unclosed_bound_table_cannot_hide_a_transitive_mutual_alias496
#print axioms one_visible_constructor_can_be_read_reflexively_outside_all_alias_endpoints496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
