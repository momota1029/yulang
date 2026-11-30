import Yulang.GeneralDeclarativeI65I74G12TwoPositionFixture526

set_option maxHeartbeats 70000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open OriginalExplicit525.Fixture

def actualZeroCenterReq526 : I72.Request :=
  {withOneActualDefault525 with demand :=
    {withOneActualDefault525.demand with arguments := [⟨10,11,12⟩,⟨22,0,23⟩]}}
def actualZeroCenterFrame526 :=
  actualDefaultFrame525 actualZeroCenterReq526 (by decide +kernel)
def expectedActualZeroCenter526 : Check408.Write :=
  {expectedDefault526 with typedRhs := .node 0 [1,0,0,0] []}

theorem a_real_original_zero_center_is_read_while_an_absent_position_is_not_fabricated526 :
    (actualZeroCenterFrame526.slots theDefaultBody526 1) = some ⟨0,0,0⟩ ∧
    shortOriginalDefaultFrame526.slots theDefaultBody526 1 = none ∧
    checkAuthoredOutputs526 actualZeroCenterFrame526 compound_decl_is_identified525
      [expectedExplicit526,expectedActualZeroCenter526] = true ∧
    checkAuthoredOutputs526 shortOriginalDefaultFrame526 compound_decl_is_identified525
      [expectedExplicit526,expectedActualZeroCenter526] = false := by
  exact ⟨rfl,rfl,by decide +kernel⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
