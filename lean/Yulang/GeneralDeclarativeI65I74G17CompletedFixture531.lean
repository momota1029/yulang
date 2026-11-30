/- Reconstruction of the original C438 public completed lower fixture, fixed original integration. No Audit import. -/
import Yulang.GeneralDeclarativeI65I74CompletedLowerEntry438
import Yulang.GeneralDeclarativeWitnessVarianceFixtures357

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
namespace Yulang.G17CompletedFixture531
open GeneralDeclarativeWitnessConstructorModes357
open GeneralDeclarations (Declaration Equation)
open GeneralSourceMetadataRows291 (Row)
open GeneralSourceMetadataBareBundle291 (InputBundle)

def seedBody : Equation := ⟨80,6,.app 20 [.var 8]⟩
def seed : Declaration := ⟨701,11,[.app 20 [.var 8]],[],[seedBody],[]⟩
def observe : Declaration := ⟨702,22,[.app 20 [.var 9]],[],[],[]⟩
def bundle (snapshotClass : GeneralSourceMetadataRows291.Class) (duplicate := false) : InputBundle :=
  let originals : List Row := [⟨20,some ⟨[.type],20⟩,.unclassified⟩]
  let snapshot : List Row := [⟨20,some ⟨[.type],20⟩,snapshotClass⟩]
  ⟨⟨.absent,originals⟩,⟨.absent,snapshot⟩,
     ⟨1,[⟨11,1,[(6,none)]⟩,⟨22,1,[]⟩]⟩, if duplicate then [seed,observe,observe] else [seed,observe]⟩

def env? (data : InputBundle) : Option Environment := do
  let source := GeneralDeclarativeWitnessVarianceFixtures357.source
  let graph ← GeneralDeclarativeWitnessSparseVariance357.compile source
  let book ← GeneralSourceMetadataBareBundle291.compile data
  return ⟨3,2,0,source,graph,book⟩

def native : Environment := (env? (bundle .unclassified)).get (by decide +kernel)
open GeneralDeclarativeI65
open GeneralDeclarativeI65.CompletedLower437
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry point)
open GeneralDictionaryAssociatedProvenance (Body lookup lookup_exact)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeEmissionForest322 (Placement)
open CommonDeclaredNominalInspection (Parameter)
open CommonNominalFullCarrier (Equivalent nominal subtype_refl)
open CommonRecursiveNominalIntervals (Endpoint)
open GeneralDeclarativeI65.I72 (fixedValueCode403)

def output0 : GeneralDeclarativeHead320.Equation := ⟨40,.nominal 20 [.variable 30]⟩
def decoy : GeneralDeclarativeHead320.Equation := ⟨40,.nominal 20 [.variable 32]⟩
def reflAtom : PresenceNormalForm.Atom Nat := .tyLe (.var 30) (.var 30)
def atoms : List (PresenceNormalForm.Atom Nat) :=
  [reflAtom,.tyLe (.var 30) (.var 32),.tyLe (.var 32) (.var 34),
    .tyLe (.var 30) (.var 34),.tyLe (.var 40) (.var 41),.tyLe (.var 41) (.var 42)]
def raw : GeneralDeclarativeHead320.State := ⟨⟨atoms,[]⟩,[output0,decoy]⟩
def nativeOrigin : Endpoint Nat := .nominal 20 [.inl (.point (.ordinary (.var 30)))]
def coValue : Parameter := ⟨.value,.covariant⟩
def opened : List Origin := [⟨10,[101],nativeOrigin⟩,
  ⟨41,[202],I72.unaryNominalPoint404 20 32⟩,⟨42,[303],I72.unaryNominalPoint404 20 34⟩,
  ⟨41,[999],I72.unaryNominalPoint404 20 32⟩]
def core : State := ⟨⟨native,raw,[]⟩,List.replicate 20 [] ++ [[coValue]],opened,[]⟩
def seedRequest : Request := ⟨[101],⟨11,[point 10],[⟨6,40⟩]⟩⟩
def seedIndex : Fin seedRequest.demand.outputs.length := ⟨0,by decide⟩
def mode : Use native 20 1 := (readUse native 20 1).get (by decide +kernel)
def originalBody : Body := .explicit seedBody

def originalPlan : B6MixedRhs401 core false (normalize (bodyPattern originalBody)) :=
  .declaredApp (params := [coValue]) 20 mode (by decide +kernel) (by decide +kernel)
    (.cons (.valuePoint 8 rfl (by decide +kernel) ()) .nil)

def atlas : B6OccurrenceAtlas401 core :=
  ⟨fun q d i b =>
    match q.demand.arguments, q.demand.outputs with
    | [a],[o] =>
      if q.occurrence = [101] ∧ q.demand.role = 11 ∧ a.lower = 10 ∧ a.center = 10 ∧ a.upper = 10 ∧
          o.name = 6 ∧ o.target = 40 ∧ d = 0 ∧ i.val = 0 then
        if source : b = originalBody then some (source.symm ▸ originalPlan) else none
      else none
    | _,_ => none⟩


open GeneralDeclarativeI65.I72
open GeneralDeclarativeI65.I72.CompletedEntry438
open Checker408 (Problem Result)

def logicalState : I72.State := ⟨core,atlas⟩
def asked : GeneralDeclarativeWhere319.Capture := ⟨40,41,42⟩
def query : GeneralDeclarativeI65.Request := ⟨[202],⟨22,[asked],[]⟩⟩
def problem : Problem := ⟨logicalState,query⟩
def desired : Result := ⟨.selected observe.id [],.selected (.node observe.id []),[]⟩

def producerEscape : List410.ExactEscapeWire :=
  ⟨(List.range 43).map (fun n => if n=10 then 0 else 1),[0,2]⟩

def observerEscape : List410.ExactEscapeWire :=
  ⟨(List.range 43).map (fun n => if n ∈ [40,41,42] then 2 else if n ∈ [30,32,34] then 1 else 0),
    [2,1,0]⟩

def wire : Wire438 := ⟨seedRequest,0,0,producerEscape,2,1,observerEscape⟩

theorem public_entry_accepts_original_completed_lower438 :
    check problem desired (.completedLower wire) = true := by decide +kernel

end Yulang.G17CompletedFixture531
