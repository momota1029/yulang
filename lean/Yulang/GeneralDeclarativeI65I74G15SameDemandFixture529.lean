import Yulang.GeneralDeclarativeI65I74G15ActualClauseFixture529

set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529.Fixture

def collidingClauseFrame529 :=
  {sourceFrame529 with placement := ⟨fun _ _ => ⟨31,32,33⟩,fun _ _ => 90⟩}

def sameDemandPayload529 (w : ClauseWire529) := (w.role,w.arguments,w.outputs)

def actualCollisionTape529 := originalClauseTape529 collidingClauseFrame529
def actualSameDemandReport529 := makeWhereReport529 collidingClauseFrame529
  [.pending,.pending,.pending]

theorem genuinely_distinct_original_structural_clauses_can_instantiate_the_same_role_and_payload529 :
    (readOriginalClause529 collidingClauseFrame529 0).map sameDemandPayload529 =
      (readOriginalClause529 collidingClauseFrame529 1).map sameDemandPayload529 ∧
    (readOriginalClause529 collidingClauseFrame529 0).map ClauseWire529.literal ≠
      (readOriginalClause529 collidingClauseFrame529 1).map ClauseWire529.literal ∧
    (readOriginalClause529 collidingClauseFrame529 0).map ClauseWire529.childOccurrence ≠
      (readOriginalClause529 collidingClauseFrame529 1).map ClauseWire529.childOccurrence := by
  decide +kernel

theorem swapping_same_payload_clauses_is_rejected_even_with_identical_diagnostic_children529 :
    let check := checkWhereReport529 collidingClauseFrame529 [.pending,.pending,.pending]
    let swapped := (actualCollisionTape529.take 2).reverse ++ actualCollisionTape529.drop 2
    check actualSameDemandReport529 = true ∧
      check {actualSameDemandReport529 with clauses := swapped} = false ∧
      (readOriginalClause529 collidingClauseFrame529 3).isNone = true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529.Fixture
