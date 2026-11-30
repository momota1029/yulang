import Yulang.GeneralDeclarativeI65I74G21CompleteRawAlternatives537
import Yulang.GeneralDeclarativeI65I74G21ScopedProperReturnFixture537

set_option maxRecDepth 31000
set_option maxHeartbeats 18000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (State Fits)
open GeneralDeclarativeHead320 (Equation)
open Yulang.QuotientObservation471 (Wire)

def extraRawDefinition537 : Equation :=
  ⟨1,.nominal 9 [.variable 5,.variable 1,.variable 12,literalScalar536 .int]⟩

def withExtraRawRow537 (row : Equation) : State :=
  replaceOrdinary536 recursiveState537
    {recursiveState537.current.ordinary with
      equations := recursiveState537.current.ordinary.equations ++ [row]}

def withUncoveredAlternative537 := withExtraRawRow537 extraRawDefinition537

theorem different_physical_unfolding_is_still_satisfied_by_the_same_actual_model537 :
    Fits withUncoveredAlternative537 actualCyclicModel537 := by
  have fit := mixed_recursive_source_state_has_an_actual_regular_fitted_model537
  refine ⟨⟨⟨fit.1.1.1,?_⟩,fit.1.2⟩,fit.2⟩
  intro actual present
  change actual ∈ recursiveState537.current.ordinary.equations ++ [extraRawDefinition537] at present
  rcases List.mem_append.mp present with original|extra
  · exact fit.1.1.2 actual original
  · cases List.mem_singleton.mp extra
    exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537

theorem one_exact_selected_row_is_not_coverage_of_every_ordinary_definition537 :
    checkedNativeSourceTable537 withUncoveredAlternative537 positions537 mixedGraphTable537 mixedNodeWires537 = true ∧
    checkParentDefinitionCoverage537 recursiveState537 positions537 mixedNodeWires537 = true ∧
    checkParentDefinitionCoverage537 (withExtraRawRow537 sameNumberRaw537) positions537 mixedNodeWires537 = true ∧
    checkParentDefinitionCoverage537 withUncoveredAlternative537 positions537 mixedNodeWires537 = false := by
  decide +kernel

theorem unmatched_original_alternative_cannot_mint_either_sign537 {k : Nat} (w : Wire 5 k) :
    replayWithLiteralAlternativeCoverage537 withUncoveredAlternative537 positions537
      mixedGraphTable537 mixedNodeWires537 0 w = none := by
  simp [replayWithLiteralAlternativeCoverage537,one_exact_selected_row_is_not_coverage_of_every_ordinary_definition537.2.2.2]

end Yulang.G21OriginalKind535.Actual.Cyclic537
