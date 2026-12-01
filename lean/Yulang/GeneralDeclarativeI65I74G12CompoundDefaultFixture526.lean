import Yulang.GeneralDeclarativeI65I74G12TwoPositionFixture526

set_option maxHeartbeats 69000000
set_option maxRecDepth 59000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open OriginalExplicit525.Fixture
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDictionaryAssociatedProvenance (Body)
open WhereAssociated432 (compareWrites432)

def originalCompoundDefault526 : Roles.Term :=
  .app 18 [.app 20 [.var 1],.var 0]
def compoundDefaultBundle526 :=
  {actualDefaultBundle525 with roles :=
    ⟨0,[⟨7,2,[(76,none),(77,some (.var 0)),(78,some originalCompoundDefault526)]⟩,⟨8,0,[]⟩]⟩}
def compoundDefaultEnv526 := (prepare compoundDefaultBundle526).get (by decide +kernel)
def compoundDefaultCore526 : GeneralDeclarativeI65.State :=
  {defaultBoundaryCore525 with current := {defaultBoundaryCore525.current with environment := compoundDefaultEnv526}}
def repeatedDefaultsReq526 : I72.Request :=
  {withOneActualDefault525 with demand :=
    {withOneActualDefault525.demand with outputs := [⟨78,83⟩,⟨77,81⟩,⟨78,84⟩]}}
def compoundDefaultFrame526 : AuthoredBodyFrame393 compoundDefaultCore526 repeatedDefaultsReq526 :=
  ⟨1,compoundDecl525,rfl,by decide +kernel,compoundFrame525.placement,compoundFrame525.input⟩

def compoundDefaultBody526 : Body := .default 7 78 originalCompoundDefault526
def compoundDefaultWire526 : Check408.TypeWire :=
  .node 8 [18] [.node 4 [20] [.node 9 [0,0,1,20,20,20] []],.node 0 [0,11,11,11] []]
def compoundDefaultFirstWrite526 : Check408.Write :=
  ⟨[710],1,0,⟨78,83⟩,compoundDefaultBody526,compoundDefaultWire526⟩
def compoundDefaultLastWrite526 : Check408.Write :=
  ⟨[710],1,2,⟨78,84⟩,compoundDefaultBody526,compoundDefaultWire526⟩
def repeatedDefaultsExactWrites526 : List Check408.Write :=
  [compoundDefaultFirstWrite526,{expectedExplicit526 with outputOrdinal := 1},compoundDefaultLastWrite526]

theorem actual_pair_and_covariant_constructor_default_keeps_both_positions_and_each_repeated_target526 :
    checkAuthoredOutputs526 compoundDefaultFrame526 compound_decl_is_identified525 repeatedDefaultsExactWrites526 = true ∧
    checkAuthoredOutputs526 compoundDefaultFrame526 compound_decl_is_identified525 repeatedDefaultsExactWrites526.reverse = false ∧
    checkAuthoredOutputs526 compoundDefaultFrame526 compound_decl_is_identified525 (repeatedDefaultsExactWrites526.take 2) = false := by
  decide +kernel

def replacedImplementationLexicalInput526 : AuthoredBodyFrame393 compoundDefaultCore526 repeatedDefaultsReq526 :=
  {compoundDefaultFrame526 with input := fun _ => ⟨901,902,903⟩}

theorem actual_role_default_does_not_borrow_the_impl_lexical_input_capture_table526 :
    (produceAuthoredOutputs526 replacedImplementationLexicalInput526 compound_decl_is_identified525).map
      (fun rows => compareWrites432 (rows.take 1) [compoundDefaultFirstWrite526] &&
        compareWrites432 (rows.drop 2) [compoundDefaultLastWrite526] &&
        ! compareWrites432 rows repeatedDefaultsExactWrites526) = some true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
