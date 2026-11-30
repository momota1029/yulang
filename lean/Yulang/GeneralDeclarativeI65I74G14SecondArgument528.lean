import Yulang.GeneralDeclarativeI65I74G14FixtureSource528

set_option maxHeartbeats 35000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528.Fixture

open GeneralDeclarativeI65 (AuthoredBodyFrame393 Origin)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)

def secondRecordDecl528 : Declaration :=
  {declaration528 with id := 84,head := [.var 19,.record 5 (.var 8) (.var 9)],associated := [requiredAssoc528]}

def secondRecordBundle528 : InputBundle :=
  {authoredBundle528 with roles := ⟨0,[⟨7,2,[(70,none)]⟩]⟩,declarations := [secondRecordDecl528]}

def secondRecordEnv528 : Environment :=
  {actualEnv528 with
    source := (GeneralSourceMetadataBareBundle291.compile secondRecordBundle528).get (by decide +kernel)}
def secondRecordCore528 : GeneralDeclarativeI65.State :=
  {actualCore528 with current := {actualCore528.current with environment := secondRecordEnv528}}
def secondRecordReq528 : Request := ⟨[812],⟨7,[⟨99,99,99⟩,a528],[⟨70,50⟩]⟩⟩
def secondRecordFrame528 : AuthoredBodyFrame393 secondRecordCore528 secondRecordReq528 :=
  ⟨0,secondRecordDecl528,rfl,by decide +kernel,actualFrame528.placement,
    fun n => if n=19 then ⟨99,99,99⟩ else actualFrame528.input n⟩

def secondLower528 : EndpointHead423.Original secondRecordCore528 a528.lower 5 :=
  ⟨lo528.field,lo528.residual,lo528.origin,lo528.attached,lo528.correctSlot,lo528.correctSyntax,lo528.equation⟩
def secondUpper528 : EndpointHead423.Original secondRecordCore528 a528.upper 5 :=
  ⟨hi528.field,hi528.residual,hi528.origin,hi528.attached,hi528.correctSlot,hi528.correctSyntax,hi528.equation⟩
def secondRecordInputs528 : EndpointHead423.Inputs secondRecordCore528 a528 5 :=
  ⟨secondLower528,secondUpper528,realEndpoints528.bounds⟩

def secondRecordSources528 (i : Fin secondRecordReq528.demand.outputs.length) :
    OriginalProjection528 secondRecordFrame528 i :=
  match i with
  | ⟨0,_⟩ =>
    ⟨⟨1,by decide +kernel⟩,5,8,9,by decide +kernel,rfl,secondRecordInputs528,.required,
      requiredAssoc528,List.mem_cons_self,rfl,rfl⟩
  | ⟨n+1,h⟩ => by
    change n+1 < 1 at h
    omega

def expectedSecondRecord528 : ProjectionWire528 :=
  {expectedReq528 with occurrence := [812],argumentOrdinal := 1}

theorem an_actual_second_argument_retains_its_own_nonpoint_record_not_the_first_position528 :
    checkProjectionTape528 secondRecordSources528 [expectedSecondRecord528] = true ∧
    checkProjectionTape528 secondRecordSources528
      [{expectedSecondRecord528 with argumentOrdinal := 0,lower := 99,center := 99,upper := 99}] = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528.Fixture
