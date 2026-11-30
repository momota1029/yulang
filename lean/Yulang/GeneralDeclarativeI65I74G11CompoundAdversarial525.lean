import Yulang.GeneralDeclarativeI65I74G11CompoundActualSource525

set_option maxHeartbeats 65000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

def mutateMiddleCompound525 (f : Check408.Write → Check408.Write) : List Check408.Write :=
  expectedCompoundWrites525.modify 1 f

def alteredVarianceWire525 : Check408.TypeWire :=
  .node 2 [111] [.node 1 [55] [.node 4 [20] [.node 10 [0,2,32,63,70,64] []],.node 0 [101,30,31,32] []]]

def alteredCaptureWire525 : Check408.TypeWire :=
  .node 2 [111] [.node 1 [55] [.node 4 [20] [.node 9 [0,0,32,61,70,62] []],.node 0 [101,30,31,32] []]]

theorem actual_compound_report_rejects_every_independent_address_and_rhs_substitution525 :
    checkActualCompound525 true (mutateMiddleCompound525 fun w => {w with occurrence := [710,0]}) = false ∧
    checkActualCompound525 true (mutateMiddleCompound525 fun w => {w with declarationOrdinal := 0}) = false ∧
    checkActualCompound525 true (mutateMiddleCompound525 fun w => {w with outputOrdinal := 2}) = false ∧
    checkActualCompound525 true (mutateMiddleCompound525 fun w => {w with target := ⟨77,82⟩}) = false ∧
    checkActualCompound525 true (mutateMiddleCompound525 fun w => {w with target := ⟨76,81⟩}) = false ∧
    checkActualCompound525 true (mutateMiddleCompound525 fun w => {w with body := .explicit ({compoundSecondEquation525 with id := 208})}) = false ∧
    checkActualCompound525 true (mutateMiddleCompound525 fun w => {w with typedRhs := .node 0 [32,63,70,64] []}) = false ∧
    checkActualCompound525 true (mutateMiddleCompound525 fun w => {w with typedRhs := alteredVarianceWire525}) = false ∧
    checkActualCompound525 true (mutateMiddleCompound525 fun w => {w with typedRhs := alteredCaptureWire525}) = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
