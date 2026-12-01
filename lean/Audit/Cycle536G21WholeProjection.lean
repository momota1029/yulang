import Yulang.GeneralDeclarativeI65I74G21WholeProjection536
import Yulang.GeneralDeclarativeI65I74G21TwoOriginalArguments535

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Yulang.G21OriginalKind535.ActualPair
open GeneralNominalCenteredHeadMatExpressions (Expr)

def intArg : Expr := .nominal 9 [.variable 6,.variable 10,.variable 11,.primitive (.scalar .int) []]
def boolArg : Expr := .nominal 9 [.variable 16,.variable 17,.variable 18,.primitive (.scalar .bool) []]

theorem exact_whole_native_pair_and_negative_controls536 :
    projectAllAuthoredInputs536 s q 0 twoRows = some [intArg,boolArg] ∧
      projectAllAuthoredInputs536 s q 0 [secondCell,firstCell] = none ∧
      projectAllAuthoredInputs536 s q 0 [secondCell] = none ∧
      projectAllAuthoredInputs536 s q 0 [firstCell,{secondCell with lower := 0,upper := 1}] = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩
end Yulang.G21OriginalKind535.ActualPair

#print axioms Yulang.G21OriginalKind535.project_all_inputs_exactly_retains_their_original_authorities536
#print axioms Yulang.G21OriginalKind535.each_projected_input_is_at_its_own_argument_position536
#print axioms Yulang.G21OriginalKind535.ActualPair.exact_whole_native_pair_and_negative_controls536
#print axioms Yulang.G21OriginalKind535.whole_projected_candidate_keeps_the_actual_requested_arity536
