import Yulang.GeneralDeclarativeI65I74G21QualifiedOperand537

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
namespace Yulang.G21OriginalKind535.Actual

open GeneralDeclarativeI65 (State)
open GeneralDeclarativeHead320 (Equation)
open CommonRecursiveNominalIntervals (Endpoint)

def sameNumberLeft537 : Endpoint Nat :=
  .nominal 9 [Fixture.row 5,Fixture.val 5,Fixture.row 12,scalarArgument .int]

def sameNumberRaw537 : Equation :=
  ⟨1,.nominal 9 [.variable 5,.variable 5,.variable 12,literalScalar536 .int]⟩

def sameNumberState537 : State :=
  replaceOrdinary536 {inlineState536 with origins := [{lo with endpoint := sameNumberLeft537},hi]}
    {inlineState536.current.ordinary with equations := [sameNumberRaw537,rawLeaf]}

def sameNumberObservation537 :=
  readFullNativeObservation537 sameNumberState537 q ok Fixture.complete inlinePositions536 0

theorem physical_same_number_is_not_the_same_typed_lower_reference537 :
    (sameNumberObservation537.map fun o => o.args.map readDirectLogicalOperand537) =
      some [some (.effectRow 5),some (.value 5),some (.effectRow 12),none] ∧
    sameNumberObservation537.map properTypedOperands537 = some [(3,.int)] := by
  exact ⟨rfl,rfl⟩

def differentPhysicalLower537 : State :=
  {sameNumberState537 with origins :=
    [{lo with endpoint := .nominal 9 [Fixture.row 5,Fixture.val 7,Fixture.row 12,scalarArgument .int]},hi]}

theorem a_written_value_reference_with_the_wrong_physical_name_is_not_repaired537 :
    (readFullNativeObservation537 differentPhysicalLower537 q ok Fixture.complete inlinePositions536 0
      |>.map fun all => all.args.map readDirectLogicalOperand537) =
      some [some (.effectRow 5),none,some (.effectRow 12),none] := rfl

end Yulang.G21OriginalKind535.Actual
