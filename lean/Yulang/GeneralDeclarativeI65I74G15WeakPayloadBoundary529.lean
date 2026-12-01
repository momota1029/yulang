import Yulang.GeneralDeclarativeI65I74G15SameDemandFixture529

set_option maxHeartbeats 14000000
set_option maxRecDepth 14000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529.Fixture

def weakOrderComparison529 (a b : List ClauseWire529) : Bool :=
  decide (a.map sameDemandPayload529 = b.map sameDemandPayload529)

theorem a_payload_only_comparison_has_a_concrete_false_positive_that_the_original_G15_checker_rejects529 :
    let original := actualCollisionTape529
    let swapped := (original.take 2).reverse ++ original.drop 2
    weakOrderComparison529 original swapped = true ∧
      swapped ≠ original ∧
      checkWhereReport529 collidingClauseFrame529 [.pending,.pending,.pending]
        {actualSameDemandReport529 with clauses := swapped} = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529.Fixture
