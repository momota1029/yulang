import Yulang.GeneralDeclarativeI65I74G18CanonicalPort532
import Yulang.GeneralDeclarativeWitnessVarianceFixtures357

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.DeepFixture
open GeneralDeclarativeI65
open GeneralDeclarations (Declaration Clause Equation)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeWitnessDeclaredState357 (point authoredRegistry)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Use readUse)
open GeneralSourceMetadataRows291 (Row)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open CommonRoleOutermostResolver (Tree Dictionary Summarizes)
open CommonNominalFullCarrier (Ty nominal subtype_refl)
open GeneralDeclarativeHead320 (Read)
open GeneralDeclarativeBounds319 (Bound)

def rootEq : Equation := ⟨301,31,.app 90 []⟩
def midEq : Equation := ⟨302,32,.app 90 []⟩
def leafEq : Equation := ⟨303,33,.app 90 []⟩
def toLeaf : Clause := ⟨304,13,[],[⟨305,33,.var 9⟩]⟩
def toMid : Clause := ⟨306,12,[.app 22 [.var 8]],[⟨307,32,.var 9⟩]⟩
def rootDecl : Declaration := ⟨41,11,[.app 22 [.app 22 [.var 8]]],[toMid],[rootEq],[⟨9,306,307⟩]⟩
def midDecl : Declaration := ⟨42,12,[.app 22 [.var 8]],[toLeaf],[midEq],[⟨9,304,305⟩]⟩
def leafDecl : Declaration := ⟨43,13,[],[],[leafEq],[]⟩

def inputBundle : InputBundle :=
  let catalogue : List Row := [⟨22,some ⟨[.type],22⟩,.invariant⟩,⟨90,some ⟨[],90⟩,.unclassified⟩]
  ⟨⟨.absent,catalogue⟩,⟨.absent,catalogue⟩,
    ⟨1,[⟨11,1,[(31,none)]⟩,⟨12,1,[(32,none)]⟩,⟨13,0,[(33,none)]⟩]⟩,
    [rootDecl,midDecl,leafDecl]⟩

def env? : Option Environment := do
  let source := GeneralDeclarativeWitnessVarianceFixtures357.source
  let graph ← GeneralDeclarativeWitnessSparseVariance357.compile source
  let book ← GeneralSourceMetadataBareBundle291.compile inputBundle
  pure ⟨3,2,0,source,graph,book⟩

def env : Environment := env?.get (by decide +kernel)
def rootHeadRow : GeneralDeclarativeHead320.Equation := ⟨10,.nominal 22 [.variable 11]⟩
def midHeadRow : GeneralDeclarativeHead320.Equation := ⟨11,.nominal 22 [.variable 12]⟩
def raw : GeneralDeclarativeHead320.State := ⟨⟨[],[]⟩,[rootHeadRow,midHeadRow]⟩

def core : GeneralDeclarativeI65.State :=
  ⟨⟨env,raw,[]⟩,List.replicate 22 [] ++ [[⟨.value,.invariant⟩]] ++ List.replicate 68 [],[],[]⟩

def rootReq : Request := ⟨[70],⟨11,[point 10],[⟨31,51⟩]⟩⟩
def midReq : Request := ⟨[70,0],⟨12,[point 11],[⟨32,52⟩]⟩⟩
def leafReq : Request := ⟨[70,0,0],⟨13,[],[⟨33,53⟩]⟩⟩
def consumer : Request := ⟨[71],⟨22,[point 53],[]⟩⟩
def atInput (_ : Nat) : Capture := point 12
def plRoot : Placement := ⟨fun _ _ => point 11,fun _ _ => 52⟩
def plMid : Placement := ⟨fun _ _ => point 11,fun _ _ => 53⟩
def rootFrame : AuthoredBodyFrame393 core rootReq :=
  ⟨0,rootDecl,by decide +kernel,by decide +kernel,plRoot,atInput⟩
def midFrame : AuthoredBodyFrame393 core midReq :=
  ⟨1,midDecl,by decide +kernel,by decide +kernel,plMid,atInput⟩
def leafFrame : AuthoredBodyFrame393 core leafReq :=
  ⟨2,leafDecl,by decide +kernel,by decide +kernel,plMid,atInput⟩

def outUse : Use env 90 0 := (readUse env 90 0).get (by decide +kernel)

def barePlan : B6MixedRhs401 core false (normalize (.app 90 [])) :=
  .declaredApp (params := []) 90 outUse (by decide +kernel) (by decide +kernel) .nil

def atlas : B6OccurrenceAtlas401 core :=
  ⟨fun q decl i b =>
    if q.occurrence == [70] && decl == 0 && i.val == 0 then
      if h : b = .explicit rootEq then some (h.symm ▸ barePlan) else none
    else if q.occurrence == [70,0] && decl == 1 && i.val == 0 then
      if h : b = .explicit midEq then some (h.symm ▸ barePlan) else none
    else if q.occurrence == [70,0,0] && decl == 2 && i.val == 0 then
      if h : b = .explicit leafEq then some (h.symm ▸ barePlan) else none
    else none⟩

def s : State := ⟨core,atlas⟩
def r0 : Fin rootReq.demand.outputs.length := ⟨0,by decide⟩
def m0 : Fin midReq.demand.outputs.length := ⟨0,by decide⟩
def l0 : Fin leafReq.demand.outputs.length := ⟨0,by decide⟩

private def appTree (slots : Nat → Option Capture) :
    NamedMixedTree401 core slots false (normalize (.app 90 [])) :=
  .declaredApp (params := []) 90 outUse (by decide +kernel) (by decide +kernel) .nil

def rootOut : NamedMixedOutput401 atlas rootFrame r0 :=
  ⟨.explicit rootEq,.explicit rootEq (by decide +kernel) rfl,barePlan,rfl,appTree _,rfl⟩

def midOut : NamedMixedOutput401 atlas midFrame m0 :=
  ⟨.explicit midEq,.explicit midEq (by decide +kernel) rfl,barePlan,rfl,appTree _,rfl⟩

def leafOut : NamedMixedOutput401 atlas leafFrame l0 :=
  ⟨.explicit leafEq,.explicit leafEq (by decide +kernel) rfl,barePlan,rfl,appTree _,rfl⟩

private theorem midRead : Read raw atInput .actual 11 (.nominal 22 [.variable 8]) := by
  have low : Read raw atInput .actual 12 (.variable 8) :=
    .capture (Bound.refl 12) (Bound.refl 12)
  apply Read.nominal (n:=1) (fun _ => 12) (fun _ => .variable 8)
  · change midHeadRow ∈ [rootHeadRow,midHeadRow]; simp
  · exact fun _ => low

def rootInput : SourceHead core rootReq rootDecl := by
  have h : Read raw atInput .actual 10 (.nominal 22 [.nominal 22 [.variable 8]]) := by
    apply Read.nominal (n:=1) (fun _ => 11) (fun _ => .nominal 22 [.variable 8])
    · change rootHeadRow ∈ [rootHeadRow,midHeadRow]; simp
    · exact fun _ => midRead
  exact .ordered atInput (.cons (.ordinary
    ⟨⟨.refl _, .refl _⟩,.nominal 22 [.nominal 22 [.variable 8]],rfl,.direct (.structural h)⟩) .nil)

def midInput : SourceHead core midReq midDecl :=
  .ordered atInput (.cons (.ordinary
    ⟨⟨.refl _, .refl _⟩,.nominal 22 [.variable 8],rfl,.direct (.structural midRead)⟩) .nil)

private theorem onePosition {n : Nat} (h : n = 1) (a b : Fin n) : a = b := by
  subst n
  exact Fin.eq_of_val_eq (by have low := a.isLt; have high := b.isLt; omega)

def rootEvent : Event s rootReq := ⟨rootFrame,rootInput,fun i => (onePosition (n := rootReq.demand.outputs.length) rfl r0 i) ▸ rootOut⟩
def midEvent : Event s midReq := ⟨midFrame,midInput,fun i => (onePosition (n := midReq.demand.outputs.length) rfl m0 i) ▸ midOut⟩
def leafEvent : Event s leafReq :=
  ⟨leafFrame,.ordered atInput .nil,fun i => (onePosition (n := leafReq.demand.outputs.length) rfl l0 i) ▸ leafOut⟩

theorem original_fixture_where_scopes_are_written_not_supplied532 :
    rootEvent.kids = [midReq] ∧ midEvent.kids = [leafReq] ∧ leafEvent.kids = [] :=
  ⟨rfl,rfl,rfl⟩

/-- This small fixture supplies the independent locally admitted
source primitives. It tests the released-output reader, not a claim
that a production candidate search has been implemented. -/
def rules : SourcePrimitives where
  elected _ q e needs :=
    needs = [] ∧
      ((q.occurrence = [70] ∧ e.frame.ordinal = 0) ∨
       (q.occurrence = [70,0] ∧ e.frame.ordinal = 1) ∨
       (q.occurrence = [70,0,0] ∧ e.frame.ordinal = 2))
  other _ _ verdict needs := verdict = .pending ∧ needs = []

theorem rootSafe : ¬ RootCycle s rootReq :=
  fun h => nomatch (show OpenTail414.checkRawDemandCycle496 raw rootReq.demand = true from
    (OpenTail414.check_raw_demand_cycle_exact496 ..).mpr h)

theorem midSafe : ¬ RootCycle s midReq :=
  fun h => nomatch (show OpenTail414.checkRawDemandCycle496 raw midReq.demand = true from
    (OpenTail414.check_raw_demand_cycle_exact496 ..).mpr h)

theorem leafSafe : ¬ RootCycle s leafReq := by
  rintro ⟨_,h,_⟩
  exact List.not_mem_nil h

def leafTrace : SourceTrace rules s leafReq (.selected 43 []) (some leafEvent) :=
  .selected leafEvent leafSafe ⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩ .nil .nil
def midTrace : SourceTrace rules s midReq (.selected 42 [.selected 43 []]) (some midEvent) :=
  .selected midEvent midSafe ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩ .nil (.cons leafTrace .nil)
def rootTrace : SourceTrace rules s rootReq (.selected 41 [.selected 42 [.selected 43 []]]) (some rootEvent) :=
  .selected rootEvent rootSafe ⟨rfl,.inl ⟨rfl,rfl⟩⟩ .nil (.cons midTrace .nil)

def producer : OriginalCompleted532 rules s :=
  ⟨⟨rootReq,.node 41 [.node 42 [.node 43 []]],r0,(rootEvent.outputs r0).receipt⟩,
    ⟨rootEvent,_,rootTrace,
      .selected (.cons (.selected (.cons (.selected .nil (.selected rfl)) .nil) (.selected rfl)) .nil)
        (.selected rfl),rfl⟩⟩

def actualLeaf : OriginalCompletedOutput532 producer :=
  ⟨[0,0],leafReq,_,leafEvent,leafTrace,
    .step (.here midTrace .nil) (.step (.here leafTrace .nil) (.here leafTrace)),
    .node 43 [],.selected .nil (.selected rfl),l0⟩

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.DeepFixture
