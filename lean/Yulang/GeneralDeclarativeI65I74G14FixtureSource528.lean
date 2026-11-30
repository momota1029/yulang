import Yulang.GeneralDeclarativeI65I74G14SameModel528
import Yulang.GeneralDeclarativeI65I74G11CompoundModel525

set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528.Fixture

open GeneralDeclarativeI65 (AuthoredBodyFrame393 Origin)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarations (Declaration Equation)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open RetainedFull445 (FullProblem liftProblem)

def a528 : Capture := ⟨10,11,12⟩
def requiredAssoc528 : Equation := ⟨40,70,.var 8⟩
def optionalAssoc528 : Equation := ⟨41,71,.var 8⟩
def residualAssoc528 : Equation := ⟨42,72,.var 9⟩
def declaration528 : Declaration :=
  ⟨83,7,[.record 5 (.var 8) (.var 9)],[],[requiredAssoc528,optionalAssoc528,residualAssoc528],[]⟩

def smallSource528 : Source 0 0 0 := ⟨[],Fin.elim0,Fin.elim0⟩
def authoredBundle528 : InputBundle :=
  ⟨⟨.absent,[]⟩,⟨.absent,[]⟩,⟨0,[⟨7,1,[(70,none),(71,none),(72,none)]⟩]⟩,[declaration528]⟩
def actualEnv528 : Environment :=
  ⟨0,0,0,smallSource528,(compile smallSource528).get (by decide +kernel),
    (GeneralSourceMetadataBareBundle291.compile authoredBundle528).get (by decide +kernel)⟩

def lowOrigin528 : Origin := ⟨10,[810,1],.ordinary (.record 5 (.var 20) (.var 30))⟩
def highOrigin528 : Origin := ⟨12,[810,2],.ordinary (.record 5 (.var 21) (.var 31))⟩

def ordinary528 : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[(10,11),(11,12)]⟩,
    [⟨10,.record 5 (.variable 20) (.variable 30)⟩,⟨12,.record 5 (.variable 21) (.variable 31)⟩]⟩

def actualCore528 : GeneralDeclarativeI65.State :=
  ⟨⟨actualEnv528,ordinary528,[]⟩,[],[lowOrigin528,highOrigin528],[]⟩
def actualState528 : I72.State := ⟨actualCore528,⟨fun _ _ _ _ => none⟩⟩
def req528 : Request := ⟨[810],⟨7,[a528],[⟨70,50⟩,⟨71,51⟩,⟨72,52⟩]⟩⟩
def problem528 : FullProblem := liftProblem ⟨actualState528,req528⟩

def actualFrame528 : AuthoredBodyFrame393 actualCore528 req528 :=
  ⟨0,declaration528,rfl,by decide +kernel,OriginalExplicit525.Fixture.compoundFrame525.placement,
    fun n => if n=8 then ⟨20,20,21⟩ else ⟨30,30,31⟩⟩

def lo528 : EndpointHead423.Original actualCore528 a528.lower 5 :=
  ⟨20,30,lowOrigin528,List.mem_cons_self,rfl,rfl,List.mem_cons_self⟩
def hi528 : EndpointHead423.Original actualCore528 a528.upper 5 :=
  ⟨21,31,highOrigin528,by simp [actualCore528],rfl,rfl,by simp [actualCore528,ordinary528,a528]⟩
def realEndpoints528 : EndpointHead423.Inputs actualCore528 a528 5 :=
  ⟨lo528,hi528,⟨.interval List.mem_cons_self,.interval (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩

def buildLane528 (i : Fin req528.demand.outputs.length) (lane : ProjectionLane528)
    (assoc : Equation) (present : assoc ∈ actualFrame528.decl.associated)
    (named : assoc.name = req528.demand.outputs[i].name)
    (used : assoc.rhs = .var (if lane = .residual then 9 else 8)) :
    OriginalProjection528 actualFrame528 i :=
  ⟨⟨0,by decide +kernel⟩,5,8,9,by decide +kernel,rfl,realEndpoints528,lane,assoc,present,named,used⟩

def fixtureSources528 (i : Fin req528.demand.outputs.length) : OriginalProjection528 actualFrame528 i :=
  match i with
  | ⟨0,_⟩ => buildLane528 _ .required requiredAssoc528 (by simp [actualFrame528,declaration528]) rfl rfl
  | ⟨1,_⟩ => buildLane528 _ .optional optionalAssoc528 (by simp [actualFrame528,declaration528]) rfl rfl
  | ⟨2,_⟩ => buildLane528 _ .residual residualAssoc528 (by simp [actualFrame528,declaration528]) rfl rfl
  | ⟨j+3,h⟩ => by
    change j+3 < 3 at h
    omega

def expectedReq528 : ProjectionWire528 :=
  ⟨[810],0,0,0,50,70,40,8,9,5,.required,[],10,11,12,20,30,21,31,[810,1],[810,2]⟩
def expectedOpt528 : ProjectionWire528 :=
  {expectedReq528 with outputOrdinal := 1,target := 51,outputName := 71,authoredEquation := 41,lane := .optional}
def expectedResidual528 : ProjectionWire528 :=
  {expectedReq528 with outputOrdinal := 2,target := 52,outputName := 72,authoredEquation := 42,lane := .residual, hidden := [5]}
def exactFixtureTape528 := [expectedReq528,expectedOpt528,expectedResidual528]

theorem an_actual_record_head_without_any_authored_center_reads_all_three_sources_at_the_actual_typed_targets528 :
    (actualCore528.origins.map Origin.slot).contains 11 = false ∧
      checkProjectionTape528 fixtureSources528 exactFixtureTape528 = true := by
  decide +kernel

theorem the_three_original_positional_observations_refuse_reordered_forged_hidden_or_other_targets528 :
    let check := checkProjectionTape528 fixtureSources528
    check exactFixtureTape528 = true ∧
    check [expectedOpt528,expectedReq528,expectedResidual528] = false ∧
    check [expectedReq528,{expectedOpt528 with label := 6},expectedResidual528] = false ∧
    check [expectedReq528,expectedOpt528,{expectedResidual528 with hidden := [6]}] = false ∧
    check [expectedReq528,expectedOpt528,{expectedResidual528 with target := 51}] = false ∧
    check [expectedReq528,{expectedOpt528 with upperIssuer := expectedReq528.lowerIssuer},expectedResidual528] = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528.Fixture
