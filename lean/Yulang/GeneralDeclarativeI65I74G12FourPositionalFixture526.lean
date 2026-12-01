import Yulang.GeneralDeclarativeI65I74G12RefDefaultFixture526

set_option maxHeartbeats 80000000
set_option maxRecDepth 59000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open OriginalExplicit525.Fixture
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)

def distantTypedDefaultTerm526 : Roles.Term := .app 5 [.var 1,.var 3]
def fourPositionDefaultDecl526 : Declaration :=
  ⟨78,14,[.var 6,.var 7,.var 8,.var 9],[],[],[]⟩
def fourPositionDefaultBundle526 : InputBundle :=
  ⟨⟨.absent,[realRefRow525]⟩,⟨.absent,[realRefRow525]⟩,
    ⟨0,[⟨14,4,[(9,some distantTypedDefaultTerm526),(10,some (.var 2))]⟩]⟩,[fourPositionDefaultDecl526]⟩
def fourPositionDefaultEnv526 : Environment :=
  ⟨1,1,1,realRefArrowSource525,realRefGraph525,
    (GeneralSourceMetadataBareBundle291.compile fourPositionDefaultBundle526).get (by decide +kernel)⟩
def fourPositionDefaultCore526 : GeneralDeclarativeI65.State :=
  {realRefCore525 with current := {realRefCore525.current with environment := fourPositionDefaultEnv526}}
def fourPositionDefaultReq526 : I72.Request :=
  ⟨[926],⟨14,[⟨11,12,13⟩,⟨21,22,23⟩,⟨31,32,33⟩,⟨41,42,43⟩],[⟨9,91⟩,⟨10,92⟩,⟨9,90⟩]⟩⟩
def fourPositionDefaultFrame526 : AuthoredBodyFrame393 fourPositionDefaultCore526 fourPositionDefaultReq526 :=
  ⟨0,fourPositionDefaultDecl526,rfl,by decide +kernel,compoundFrame525.placement,fun _ => ⟨71,72,73⟩⟩
theorem fourPositionDefaultIdent526 : fourPositionDefaultDecl526.Identified :=
  GeneralDeclarativeWitnessChecks349.identified (by decide +kernel)

def expectedDistantDefaultWire526 : Check408.TypeWire :=
  .node 4 [5] [.node 11 [1,0,1,22,22,22] [],.node 10 [0,2,3,42,42,42] []]
def expectedDistantDefaultFirst526 : Check408.Write :=
  ⟨[926],0,0,⟨9,91⟩,.default 14 9 distantTypedDefaultTerm526,expectedDistantDefaultWire526⟩
def expectedDistantDefaultMiddle526 : Check408.Write :=
  ⟨[926],0,1,⟨10,92⟩,.default 14 10 (.var 2),.node 0 [2,32,32,32] []⟩
def expectedDistantDefaultLast526 : Check408.Write :=
  {expectedDistantDefaultFirst526 with outputOrdinal := 2,target := ⟨9,90⟩}

theorem an_actual_four_argument_role_retains_distant_row_and_value_sources_and_all_outputs526 :
    let check := checkAuthoredOutputs526 fourPositionDefaultFrame526 fourPositionDefaultIdent526
    check [expectedDistantDefaultFirst526,expectedDistantDefaultMiddle526,expectedDistantDefaultLast526] = true ∧
    check [expectedDistantDefaultLast526,expectedDistantDefaultMiddle526,expectedDistantDefaultFirst526] = false ∧
    check [expectedDistantDefaultFirst526,expectedDistantDefaultMiddle526] = false ∧
    check [{expectedDistantDefaultFirst526 with typedRhs := .node 4 [5] [.node 11 [1,0,1,22,22,22] [],.node 10 [0,2,3,32,32,32] []]},
      expectedDistantDefaultMiddle526,expectedDistantDefaultLast526] = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
