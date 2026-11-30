import Yulang.GeneralDeclarativeI65I74G12DefaultMeaning526
import Yulang.GeneralDeclarativeI65I74G11ActualRowValueSyntax525

set_option maxHeartbeats 70000000
set_option maxRecDepth 59000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open OriginalExplicit525.Fixture
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarations (Declaration)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeWitnessConstructorModes357 (Environment readUse)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open RefPositions441 (layout)
open WhereAssociated432 (compareWrites432)

def positionalRefDefaultTerm526 : Roles.Term := .app 5 [.var 0,.var 1]
def positionalRefDefaultDecl526 : Declaration := ⟨77,13,[.var 3,.var 4],[],[],[]⟩
def positionalRefDefaultBundle526 : InputBundle :=
  ⟨⟨.absent,[realRefRow525]⟩,⟨.absent,[realRefRow525]⟩,
    ⟨0,[⟨13,2,[(9,some positionalRefDefaultTerm526)]⟩]⟩,[positionalRefDefaultDecl526]⟩
def positionalRefDefaultEnv526 : Environment :=
  ⟨1,1,1,realRefArrowSource525,realRefGraph525,
    (GeneralSourceMetadataBareBundle291.compile positionalRefDefaultBundle526).get (by decide +kernel)⟩
def positionalRefDefaultCore526 : GeneralDeclarativeI65.State :=
  {realRefCore525 with current := {realRefCore525.current with environment := positionalRefDefaultEnv526}}
def positionalRefDefaultReq526 : I72.Request :=
  ⟨[921],⟨13,[⟨11,12,13⟩,⟨21,22,23⟩],[⟨9,85⟩]⟩⟩
def positionalRefDefaultFrame526 : AuthoredBodyFrame393 positionalRefDefaultCore526 positionalRefDefaultReq526 :=
  ⟨0,positionalRefDefaultDecl526,rfl,by decide +kernel,compoundFrame525.placement,fun _ => ⟨90,91,92⟩⟩
theorem positionalRefDefaultIdent526 : positionalRefDefaultDecl526.Identified :=
  GeneralDeclarativeWitnessChecks349.identified (by decide +kernel)

def expectedPositionalRefDefaultWire526 : Check408.TypeWire :=
  .node 4 [5] [.node 11 [1,0,0,12,12,12] [],.node 10 [0,2,1,22,22,22] []]
def expectedPositionalRefDefault526 : Check408.Write :=
  ⟨[921],0,0,⟨9,85⟩,.default 13 9 positionalRefDefaultTerm526,expectedPositionalRefDefaultWire526⟩

theorem actual_role_default_uses_two_distinct_kinds_and_original_positional_centers526 :
    checkAuthoredOutputs526 positionalRefDefaultFrame526 positionalRefDefaultIdent526 [expectedPositionalRefDefault526] = true ∧
    checkAuthoredOutputs526 positionalRefDefaultFrame526 positionalRefDefaultIdent526
      [{expectedPositionalRefDefault526 with typedRhs := .node 4 [5] [.node 11 [1,0,1,22,22,22] [],.node 10 [0,2,0,12,12,12] []]}] = false ∧
    checkAuthoredOutputs526 positionalRefDefaultFrame526 positionalRefDefaultIdent526
      [{expectedPositionalRefDefault526 with typedRhs := .node 4 [5] [.node 11 [1,0,0,11,12,13] [],.node 10 [0,2,1,21,22,23] []]}] = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
