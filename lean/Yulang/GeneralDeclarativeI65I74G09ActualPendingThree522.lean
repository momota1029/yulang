import Yulang.GeneralDeclarativeI65I74G09SignedAmbiguity522
import Yulang.GeneralDeclarativeI65I74G08ActualPendingRoster520

set_option maxHeartbeats 57000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open WholeMerge517
open WholeMerge517.Fixture
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (PendingCandidate AuthoredCandidate SourceHead)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)

def otherRealCapture522 : Declaration := {organicCapture520 with id := 96, head := [.var 131]}
def waitingThreeBundle522 := {waitingBundle520 with declarations := [pendingInspector520,organicCapture520,otherRealCapture522]}
def waitingThreeEnvironment522 := (prepare waitingThreeBundle522).get (by decide +kernel)
def waitingThreeCore522 : GeneralDeclarativeI65.State :=
  {waitingCore520 with current := {waitingCore520.current with environment := waitingThreeEnvironment522}}
def waitingThreeProblem522 : FullProblem :=
  liftProblem ⟨⟨waitingThreeCore522,⟨fun _ _ _ _ => none⟩⟩,waitingRequest520⟩
def waitingThreeLedger522 : SourceLedger502 waitingThreeProblem522 where
  done := waitingSourceLedger520.done
  backed := waitingSourceLedger520.backed
  table := waitingSourceTable520
  frames := []
  tableAttached := waitingSourceLedger520.tableAttached
  released := waitingSourceLedger520.released
  visible := waitingSourceLedger520.visible

def genuineThirdPending522 : PendingCandidate waitingThreeCore522 waitingRequest520 pendingInspector520 :=
  ⟨realPendingInspector520.index,realPendingInspector520.arg,realPendingInspector520.input,
    realPendingInspector520.head,realPendingInspector520.source,realPendingInspector520.written,
    realPendingInspector520.complete,realPendingInspector520.authority,realPendingInspector520.original,
    realPendingInspector520.fromLower,realPendingInspector520.tag,realPendingInspector520.structural,
    realPendingInspector520.appears,realPendingInspector520.onlyPending,realPendingInspector520.noIndependent⟩

theorem waitingThreeInspectorReady522 : DeclarationReady (authoredRegistry waitingThreeCore522.current) pendingInspector520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
theorem waitingThreeFirstReady522 : DeclarationReady (authoredRegistry waitingThreeCore522.current) organicCapture520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
theorem waitingThreeSecondReady522 : DeclarationReady (authoredRegistry waitingThreeCore522.current) otherRealCapture522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def waitingThreeChecked522 : CheckedTable waitingThreeCore522.current :=
  ⟨[pendingInspector520,organicCapture520,otherRealCapture522],fun d listed => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl
    · exact waitingThreeInspectorReady522
    · exact waitingThreeFirstReady522
    · exact waitingThreeSecondReady522⟩

theorem a_bare_original_input_can_match_without_the_missing_constructor_attestation522 (binder : Nat) :
    GeneralDeclarativeI65.DeepHead waitingThreeCore522 (fun _ => ⟨10,11,12⟩) ⟨10,11,12⟩ (.var binder) := by
  refine .ordinary ⟨⟨.interval (by decide +kernel),.interval (by decide +kernel)⟩,
    .variable binder,rfl,.direct (.structural (.capture (.refl _) (.refl _)))⟩

def waitingThreeFirst522 : AuthoredCandidate waitingThreeCore522 waitingRequest520 organicCapture520 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    waitingThreeFirstReady522.signature,.ordered _ (.cons (a_bare_original_input_can_match_without_the_missing_constructor_attestation522 130) .nil)⟩
def waitingThreeSecond522 : AuthoredCandidate waitingThreeCore522 waitingRequest520 otherRealCapture522 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    waitingThreeSecondReady522.signature,.ordered _ (.cons (a_bare_original_input_can_match_without_the_missing_constructor_attestation522 131) .nil)⟩

def waitingThreeRead522 : G09OriginalReader522 waitingThreeLedger522 := fun _ _ d _ =>
  if a : pendingInspector520 = d then
    some (.waiting (a ▸ genuineThirdPending522))
  else if a : organicCapture520 = d then
    some (.originalMatch (.legacy (a ▸ waitingThreeFirst522)))
  else if a : otherRealCapture522 = d then
    some (.originalMatch (.legacy (a ▸ waitingThreeSecond522)))
  else none

def waitingThreeG09Tape522 :=
  readG09OriginalRoster522 waitingThreeRead522 0 (visible485 waitingThreeProblem522)
def waitingThreeSigned522 :=
  produceOpenSignedReceipt519 waitingThreeProblem522 waitingThreeChecked522 mixedOpenPositions519
    openLowerDefinedRel519 outerPermission520

def runActualPendingWithTwoMatches522 : Option (List (Nat × Bool) × Bool) := do
  let (coords,receipt) ← waitingThreeSigned522
  let bits ← readOpenSignedRoster519 waitingThreeProblem522 waitingThreeChecked522 mixedOpenPositions519
      openLowerDefinedRel519 coords outerPermission520 receipt
  pure (bits,checkOriginalSignedG09Ambiguity522 waitingThreeRead522 .stableFileEnd waitingThreeChecked522
    mixedOpenPositions519 openLowerDefinedRel519 coords outerPermission520 receipt [95,96] X6Ambiguous417.report417)

theorem two_real_matches_do_not_hide_an_actually_pending_third_candidate_on_a_safe_signed_tape522 :
    (waitingThreeG09Tape522.map fun t => (t.rawOrdinals,t.canonicalIds,t.waiting)) =
      some ([0,1,2],[95,96],true) ∧
    runActualPendingWithTwoMatches522 = some ([(0,false),(1,false),(2,false)],false) := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
