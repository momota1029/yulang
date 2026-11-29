import Yulang.GeneralDeclarativeI65I74G08WholePlainReplay517
import Yulang.GeneralDeclarativeWitnessCoverageFixture357

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeI65 (Origin B6OccurrenceAtlas401)
open GeneralDeclarativeWitnessCoverageFixture357 (catalog prepare)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open GeneralNominalCommonBridge (Assignment)
open PlainMerged416 (variantRow416 originX6)
open CommonNominalFullCarrier (Ty variant Equivalent)

def fixtureTag517 : Nat := 17
def threeBinderTree517 : PlainTagTree517 := .merge (.binder 101) (.merge (.binder 102) (.binder 103))
def threeBinderDecl517 : Declaration := ⟨81,7,[authoredPlainTagTree517 fixtureTag517 threeBinderTree517],[],[],[]⟩

def nominalAlternative517 : Declaration :=
  ⟨82,7,[.join (.variant fixtureTag517 (.app 20 [.var 111]))
                 (.variant fixtureTag517 (.app 20 [.var 112]))],[],[],[]⟩

def mergeBundle517 : InputBundle :=
  ⟨⟨.absent,catalog⟩,⟨.absent,catalog⟩,⟨0,[⟨7,1,[]⟩]⟩,[threeBinderDecl517,nominalAlternative517]⟩

def mergeFixtureEnv517 := (prepare mergeBundle517).get (by decide +kernel)
def mergeFixtureOrigin517 : Origin := ⟨11,[701],originX6 fixtureTag517 31⟩
def otherFixtureOrigin517 : Origin := ⟨90,[702],originX6 fixtureTag517 41⟩

def wholeFixtureRows517 : List Equation :=
  [variantRow416 10 fixtureTag517 30, variantRow416 11 fixtureTag517 31,
   variantRow416 12 fixtureTag517 32, ⟨31,.join (.variable 40) (.variable 41)⟩]

def mergeFixtureCore517 : GeneralDeclarativeI65.State :=
  ⟨⟨mergeFixtureEnv517,⟨⟨[],[]⟩,wholeFixtureRows517⟩,[]⟩,[],
    [mergeFixtureOrigin517,otherFixtureOrigin517],[]⟩

def mergeFixtureState517 : I72.State :=
  ⟨mergeFixtureCore517,⟨fun _ _ _ _ => none⟩⟩

def mergeFixtureRequest517 : I72.Request :=
  ⟨[700],⟨7,[⟨10,11,12⟩],[]⟩⟩

def genuineWholeWords517 : List (Nat × WholeCaptureWord517) :=
  [(101,(30,31,32)),(102,(30,31,32)),(103,(30,31,32))]

def threeBinderWire517 : PlainMergeReadWire517 :=
  ⟨0,⟨0,0,0,1,2,3⟩,genuineWholeWords517⟩

def splitArmWire517 : PlainMergeReadWire517 :=
  {threeBinderWire517 with
    claimed := [(101,(40,40,40)),(102,(41,41,41)),(103,(30,31,32))]}

def wrongOriginWire517 : PlainMergeReadWire517 :=
  {threeBinderWire517 with rows := {threeBinderWire517.rows with origin := 1}}

def wrongNominalLaneWire517 : PlainMergeReadWire517 :=
  {threeBinderWire517 with rawDeclaration := 1}

theorem three_literal_binders_receive_the_real_whole_span_and_keep_source_order517 :
    (readExactPlainWhole517 mergeFixtureState517 mergeFixtureRequest517 fixtureTag517 threeBinderWire517).map
      (fun a => (a.tree.binders, literalWholeCaptureWord517 a.place.payload,
        a.place.source.issuer)) = some ([101,102,103],(30,31,32),[701]) := by
  decide +kernel

theorem arm_apportionment_wrong_origin_and_nominal_as_plain_are_all_refused517 :
    checkWholePlain517 mergeFixtureState517 mergeFixtureRequest517 fixtureTag517 splitArmWire517 = false ∧
    checkWholePlain517 mergeFixtureState517 mergeFixtureRequest517 fixtureTag517 wrongOriginWire517 = false ∧
    checkWholePlain517 mergeFixtureState517 mergeFixtureRequest517 fixtureTag517 wrongNominalLaneWire517 = false := by
  decide +kernel

def fixtureFirstTy517 : Ty := .base .str
def fixtureSecondTy517 : Ty := variant 99 (.base .str)
def fixtureWholeTy517 : Ty := .union fixtureFirstTy517 fixtureSecondTy517

def mergeFixtureAssignment517 : Assignment := fun i =>
  (if i = 10 ∨ i = 11 ∨ i = 12 then variant fixtureTag517 fixtureWholeTy517
   else if i = 30 ∨ i = 31 ∨ i = 32 then fixtureWholeTy517
   else if i = 40 then fixtureFirstTy517
   else if i = 41 then fixtureSecondTy517
   else .base .int,Common.rowEmpty)

def mergeFixtureModel517 : I72.Model :=
  ⟨mergeFixtureAssignment517,fun _ => none,fun i =>
    if i = 11 then some mergeFixtureOrigin517.endpoint
    else if i = 90 then some otherFixtureOrigin517.endpoint else none⟩

theorem real_three_binder_merge_has_an_old_fit_with_a_noninteger_union517 :
    Fits mergeFixtureState517 mergeFixtureModel517 ∧
    (mergeFixtureModel517.assignment 31).1 = .union (.base .str) (variant 99 (.base .str)) := by
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,rfl⟩
  · intro row present
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at present
    cases present
  · intro row present
    change row ∈ ([] : List (Nat × Nat)) at present
    cases present
  · intro row present
    change row ∈ wholeFixtureRows517 at present
    simp only [wholeFixtureRows517,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl <;> exact eqv_refl _
  · intro row present
    change row ∈ [] at present
    cases present
  · intro row present
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl <;> rfl

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
