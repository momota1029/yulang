import Yulang.GeneralDeclarativeI65I74G12FixedProof526
import Yulang.GeneralDeclarativeI65I74G11ActualDefaultBoundary525

set_option maxHeartbeats 65000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open OriginalExplicit525.Fixture
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDictionaryAssociatedProvenance (Body)
open WhereAssociated432 (compareWrites432)

def theDefaultBody526 : Body := .default 7 78 (.var 1)
def supersededDefaultBody526 : Body := .default 7 77 (.var 0)
def expectedExplicit526 : Check408.Write :=
  ⟨[710],1,0,⟨77,81⟩,compoundSecondBody525,realCompoundWire525⟩
def expectedDefault526 : Check408.Write :=
  ⟨[710],1,1,⟨78,83⟩,theDefaultBody526,.node 0 [1,20,20,20] []⟩
def expectedMixedWrites526 : List Check408.Write := [expectedExplicit526,expectedDefault526]

def checkActualMixedDefaults526 (ws : List Check408.Write) : Bool :=
  checkAuthoredOutputs526 onlyOneOutputDefaults525 compound_decl_is_identified525 ws

theorem a_genuine_second_position_default_and_a_different_named_explicit_share_one_ordered_tape526 :
    checkActualMixedDefaults526 expectedMixedWrites526 = true ∧
    checkActualMixedDefaults526 expectedMixedWrites526.reverse = false ∧
    checkActualMixedDefaults526 [expectedExplicit526] = false ∧
    checkActualMixedDefaults526 [expectedDefault526] = false := by
  decide +kernel

theorem the_same_name_default_is_refused_even_when_authored_but_a_different_name_is_read526 :
    ((sourceOutputAtlas526 onlyOneOutputDefaults525).read withOneActualDefault525 1
      ⟨0,by decide +kernel⟩ supersededDefaultBody526).isSome = false ∧
    ((sourceOutputAtlas526 onlyOneOutputDefaults525).read withOneActualDefault525 1
      ⟨0,by decide +kernel⟩ compoundSecondBody525).isSome = true ∧
    ((sourceOutputAtlas526 onlyOneOutputDefaults525).read withOneActualDefault525 1
      ⟨1,by decide +kernel⟩ theDefaultBody526).isSome = true ∧
    checkActualMixedDefaults526 [{expectedExplicit526 with body := supersededDefaultBody526, typedRhs := .node 0 [0,11,11,11] []},expectedDefault526] = false := by
  decide +kernel

theorem each_physical_default_coordinate_is_essential_not_a_fallback_or_an_endpoint526 :
    checkActualMixedDefaults526 [expectedExplicit526,{expectedDefault526 with typedRhs := .node 0 [1,22,22,22] []}] = false ∧
    checkActualMixedDefaults526 [expectedExplicit526,{expectedDefault526 with typedRhs := .node 0 [1,23,23,23] []}] = false ∧
    checkActualMixedDefaults526 [expectedExplicit526,{expectedDefault526 with typedRhs := .node 0 [0,11,11,11] []}] = false ∧
    checkActualMixedDefaults526 [expectedExplicit526,{expectedDefault526 with typedRhs := .node 0 [1,22,20,23] []}] = false ∧
    checkActualMixedDefaults526 [expectedExplicit526,{expectedDefault526 with target := ⟨78,81⟩}] = false ∧
    checkActualMixedDefaults526 [expectedExplicit526,{expectedDefault526 with occurrence := [710,1]}] = false := by
  decide +kernel

def shortOriginalDefaultReq526 : I72.Request :=
  {withOneActualDefault525 with demand := {withOneActualDefault525.demand with arguments := [⟨10,11,12⟩]}}
def shortOriginalDefaultFrame526 :=
  actualDefaultFrame525 shortOriginalDefaultReq526 (by decide +kernel)

theorem missing_second_role_input_refuses_the_complete_tape_instead_of_filling_zero526 :
    (shortOriginalDefaultFrame526.slots theDefaultBody526 1).isSome = false ∧
    ((sourceOutputAtlas526 shortOriginalDefaultFrame526).read shortOriginalDefaultReq526 1
      ⟨1,by decide +kernel⟩ theDefaultBody526).isSome = true ∧
    (produceAuthoredOutputs526 shortOriginalDefaultFrame526 compound_decl_is_identified525).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
