import Yulang.GeneralDeclarativeI65I74G09ActualPendingThree522
import Yulang.GeneralDeclarativeI65I74G08OpenReturningChildFixture519

set_option maxHeartbeats 58000000
set_option maxRecDepth 53000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture

open WholeMerge517
open WholeMerge517.Fixture
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (AuthoredCandidate DeepHead)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry point)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)

def g09ReturningInspector522 : Declaration :=
  {positiveStructuralHead519 with
    head := [.variant fixtureTag517 (.variant childReturnTag519 (.var 132))]}
def g09ReturningBundle522 :=
  {openStructuralBundle519 with declarations := [g09ReturningInspector522,organicCapture520,otherRealCapture522]}
def g09ReturningEnv522 := (prepare g09ReturningBundle522).get (by decide +kernel)
def g09ReturningCore522 : GeneralDeclarativeI65.State :=
  {openReturningChildCore519 with current :=
    {openReturningChildCore519.current with environment := g09ReturningEnv522}}
def g09ReturningRequest522 : I72.Request :=
  {openReturningChildProblem519.old.root with demand :=
    {openReturningChildProblem519.old.root.demand with arguments := [point 10]}}
def g09ReturningProblem522 : FullProblem :=
  liftProblem ⟨⟨g09ReturningCore522,⟨fun _ _ _ _ => none⟩⟩,g09ReturningRequest522⟩

def g09ReturningTable522 : Table := ⟨g09ReturningCore522.current.ordinary.equations,[],[]⟩
def g09ReturningAttached522 : Attached g09ReturningCore522.current.ordinary g09ReturningTable522 :=
  (attach _ _).get (by decide +kernel)
def g09ReturningLedger522 : SourceLedger502 g09ReturningProblem522 where
  done := (· ∈ g09ReturningTable522.released)
  backed := support g09ReturningAttached522
  table := g09ReturningTable522
  frames := []
  tableAttached := ⟨g09ReturningAttached522⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff g09ReturningAttached522 e).symm

theorem g09ReturningInspectorReady522 : DeclarationReady (authoredRegistry g09ReturningCore522.current) g09ReturningInspector522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
theorem g09ReturningFirstReady522 : DeclarationReady (authoredRegistry g09ReturningCore522.current) organicCapture520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
theorem g09ReturningSecondReady522 : DeclarationReady (authoredRegistry g09ReturningCore522.current) otherRealCapture522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def g09ReturningChecked522 : CheckedTable g09ReturningCore522.current :=
  ⟨[g09ReturningInspector522,organicCapture520,otherRealCapture522],fun d listed => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl
    · exact g09ReturningInspectorReady522
    · exact g09ReturningFirstReady522
    · exact g09ReturningSecondReady522⟩

theorem returning_bare_proof522 (x : Nat) :
    DeepHead g09ReturningCore522 (fun _ => point 10) (point 10) (.var x) :=
  .ordinary ⟨⟨.refl _, .refl _⟩,.variable x,rfl,.direct (.structural (.capture (.refl _) (.refl _)))⟩
theorem returning_inspecting_proof522 :
    DeepHead g09ReturningCore522 (fun _ => point 30) (point 10)
      (.variant fixtureTag517 (.variant childReturnTag519 (.var 132))) := by
  refine .ordinary ⟨⟨.refl _, .refl _⟩,.variant fixtureTag517 (.variant childReturnTag519 (.variable 132)),
    rfl,.direct (.structural ?_)⟩
  exact .variant (child := 30) (by decide +kernel) (.variant (child := 30) (by decide +kernel) (.capture (.refl _) (.refl _)))

def returningInspectorCandidate522 : AuthoredCandidate g09ReturningCore522 g09ReturningRequest522 g09ReturningInspector522 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    g09ReturningInspectorReady522.signature,.ordered _ (.cons returning_inspecting_proof522 .nil)⟩
def returningFirstCandidate522 : AuthoredCandidate g09ReturningCore522 g09ReturningRequest522 organicCapture520 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    g09ReturningFirstReady522.signature,.ordered _ (.cons (returning_bare_proof522 130) .nil)⟩
def returningSecondCandidate522 : AuthoredCandidate g09ReturningCore522 g09ReturningRequest522 otherRealCapture522 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    g09ReturningSecondReady522.signature,.ordered _ (.cons (returning_bare_proof522 131) .nil)⟩
def g09ReturningRead522 : G09OriginalReader522 g09ReturningLedger522 := fun _ _ d _ =>
  if a : g09ReturningInspector522 = d then
    some (.originalMatch (.legacy (a ▸ returningInspectorCandidate522)))
  else if a : organicCapture520 = d then
    some (.originalMatch (.legacy (a ▸ returningFirstCandidate522)))
  else if a : otherRealCapture522 = d then
    some (.originalMatch (.legacy (a ▸ returningSecondCandidate522)))
  else none
def g09ReturningPermit522 (raw : Nat) (key : CandidateVisitKey485 4) : Bool :=
  decide (raw = 0 ∧ key = exactOpenTagKey519)
def g09ReturningSigned522 :=
  produceOpenSignedReceipt519 g09ReturningProblem522 g09ReturningChecked522 openReturningChildPositions519
    openLowerDefinedRel519 g09ReturningPermit522

def g09ReturningReadAndDecide522 : Option (List Nat × List (Nat × Bool) × Bool) := do
  let t ← readG09OriginalRoster522 g09ReturningRead522 0 (visible485 g09ReturningProblem522)
  let (coords,receipt) ← g09ReturningSigned522
  let bits ← readOpenSignedRoster519 g09ReturningProblem522 g09ReturningChecked522 openReturningChildPositions519
      openLowerDefinedRel519 coords g09ReturningPermit522 receipt
  pure (t.canonicalIds,bits,checkOriginalSignedG09Ambiguity522 g09ReturningRead522 .stableFileEnd
    g09ReturningChecked522 openReturningChildPositions519 openLowerDefinedRel519 coords g09ReturningPermit522
    receipt [86,95,96] X6Ambiguous417.report417)

theorem a_genuine_required_child_return_wins_over_all_three_original_positive_assessments522 :
    OpenTail414.checkRawDemandCycle496 g09ReturningCore522.current.ordinary g09ReturningRequest522.demand = false ∧
    g09ReturningReadAndDecide522 = some ([86,95,96],[(0,true),(1,false),(2,false)],false) := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
