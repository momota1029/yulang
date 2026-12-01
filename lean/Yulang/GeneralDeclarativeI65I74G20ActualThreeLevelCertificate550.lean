import Yulang.GeneralDeclarativeI65I74G20OriginalFacts550
import Yulang.GeneralDeclarativeI65I74G20ActualReport534

set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
namespace Yulang.I107FixedGoals550
namespace ThreeLevel
open Yulang.G20OriginalEnd534.ActualRawThree
open CommonRecursiveNominalIntervals (Obligation)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)
open GeneralDeclarativeI65.I72.NestedInvariant440 (inv)

private def four (f : Bool → Bool → G20Tree) (x y : Bool) := [f x x,f x y,f y x,f y y]

def leaf20 (x y : Bool) : G20Tree := .valueLeaf [2*(if x then 1 else 0)+(if y then 1 else 0)]

def inner20 (x y : Bool) : G20Tree := .nominal 42 [(⟨0,innerContra⟩,four leaf20 x y)]

def mid20 (x y : Bool) : G20Tree := .nominal 20 [(⟨0,middleCov⟩,four inner20 x y)]

def legacyOuter20 : G20Tree := .nominal 21 [(⟨0,inv⟩,four mid20 false true)]

def complete20 : G20Tree := mid20 false true

def missingCross20 : G20Tree :=
  .nominal 20 [(⟨0,middleCov⟩,[inner20 false false,inner20 true false,inner20 true true])]

def wrongDeclaredMode20 : G20Tree :=
  .nominal 20 [(⟨0,inv⟩,four inner20 false true)]

def wrongFact20 : G20Tree :=
  let bad := .nominal 42 [(⟨0,innerContra⟩,[leaf20 false false,leaf20 false false,leaf20 true false,leaf20 true true])]
  .nominal 20 [(⟨0,middleCov⟩,[inner20 false false,bad,inner20 true false,inner20 true true])]

def query20 : Obligation Nat := .value (midWindow false) (midWindow true)

theorem the_legacy_invariant_outer_c534_is_not_mislabeled_as_a_new_declared_scope :
    inspectG20Tree s originalOrdinaryFacts20 32 false (.value (endpoint false) (endpoint true))
      legacyOuter20 = false := by decide +kernel

theorem the_actual_three_level_source_checks_all_crossings_but_not_an_omission_or_fabrication :
    inspectG20Tree s originalOrdinaryFacts20 32 true query20 complete20 = true ∧
    inspectG20Tree s originalOrdinaryFacts20 32 true query20 missingCross20 = false ∧
    inspectG20Tree s originalOrdinaryFacts20 32 true query20 wrongDeclaredMode20 = false ∧
    inspectG20Tree s originalOrdinaryFacts20 32 true query20 wrongFact20 = false := by
  decide +kernel

theorem the_actual_original_three_level_report_and_new_comparison_refer_to_the_same_fitting_state :
    scopedReportCheck ⟨990,0,0,1⟩ ⟨0,1,2,3⟩ actualReport = true ∧
    GeneralDeclarativeI65.Fits s fitModel ∧
    ContextDerives s.modes fitModel.assignment true (midWindow false) (midWindow true) := by
  exact ⟨scoped_report_checks_the_original_three_level_positive_case534.1,
    current_three_level_sample_has_a_fitting_model_and_no_native_center.1,
    a_checked_finite_tree_comparison_holds_in_every_model_of_the_same_original_state
      s originalOrdinaryFacts20 fitModel current_three_level_sample_has_a_fitting_model_and_no_native_center.1
      32 true query20 complete20 the_actual_three_level_source_checks_all_crossings_but_not_an_omission_or_fabrication.1⟩

end ThreeLevel
end Yulang.I107FixedGoals550
