import Yulang.GeneralDeclarativeI65I74G08OpenSignedBodyReport519
import Yulang.GeneralDeclarativeI65I74G08PlainReportFixture518
import Yulang.GeneralDeclarativeI65I74G08OpenFootprintFixture519
import Yulang.GeneralDeclarativeI65I74G08ComputeOpenReceipt519

set_option maxHeartbeats 38000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredCandidate CandidateTape SourceHead)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarations (DeclarationChecked)
open GeneralDeclarativeOrigins321 (Supported backed_iff)
open GeneralDeclarativePriority321 (RootRecurs)
open SourceSupport502 (SourceLedger502)
open ResidualScope508 (OriginalSelectedTree508 SelectedEvent508 ActualEventCell509 PhysicalEvent509
  ForestCode509 readOriginalEventTable509 requestEq509)
open CommonRoleOutermostResolver (Dictionary)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)
open OpenTail414 (check_raw_demand_cycle_exact496)

open RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarativeI65 (B6OccurrenceAtlas401 B6MixedRhs401)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open CandidateTape485

def signedOpenRows519 := openLowerDefinedCore519.current.ordinary.equations
def signedOpenFrame519 : AuthoredBodyFrame393 openLowerDefinedCore519 literalPlainRequest518 :=
  ⟨0,literalPlainDecl518,rfl,by decide +kernel,literalPlainFrame518.placement,literalPlainFrame518.input⟩

def signedOpenB6Plan519 : B6MixedRhs401 openLowerDefinedCore519 false
    (normalize (bodyPattern literalPlainBody518)) := .binder 101 ()

def signedOpenAtlas519 : B6OccurrenceAtlas401 openLowerDefinedCore519 :=
  ⟨fun q ord i body =>
    letI := requestEq509
    if q = literalPlainRequest518 ∧ ord = 0 ∧ i.val = 0 then
      if h : literalPlainBody518 = body then some (h ▸ signedOpenB6Plan519) else none
    else none⟩

def signedOpenState519 : I72.State := ⟨openLowerDefinedCore519,signedOpenAtlas519⟩
def signedOpenProblem519 : FullProblem := liftProblem ⟨signedOpenState519,literalPlainRequest518⟩

def signedOpenBacking519 : Supported openLowerDefinedCore519.current.ordinary (fun _ => False) where
  derivesFrom e
    | .source => e ∈ signedOpenRows519
    | .output _ => False
  ordinary := by
    intro e origin h
    cases origin with
    | source => exact h
    | output _ => exact False.elim h

def signedOpenLedger519 : SourceLedger502 signedOpenProblem519 where
  done := fun _ => False
  backed := signedOpenBacking519
  table := ⟨signedOpenRows519,[],[]⟩
  frames := []
  tableAttached := ⟨⟨fun _ h => h,fun _ h => False.elim (List.not_mem_nil h)⟩⟩
  released := by intro _ h; cases h
  visible := by
    intro e
    change e ∈ signedOpenRows519 ↔ _
    show e ∈ signedOpenRows519 ↔
      e ∈ (GeneralDeclarativeOrigins321.restriction signedOpenBacking519).equations
    rw [backed_iff signedOpenBacking519 e]
    exact ⟨fun h => ⟨.source,h,.source⟩,fun ⟨_,h,k⟩ => by
      cases k with
      | source => exact h
      | completed bad => exact False.elim bad⟩

def signedOpenCandidateReader519 : OriginalCandidateReader518 signedOpenProblem519
    (PlainSourceRows518 signedOpenLedger519) :=
  fun _ ord d _ =>
    (readPlainCandidateAtOriginalSlot518 (p:=signedOpenProblem519) _ ord d signedOpenFrame519
      literal_plain_declaration_is_ready_in_source_scope_even_with_a_nullary_where518
      [(actualLocalWholeReport517,localWholePhysicalWitness517)]).map fun a =>
        .matched (.wholePlain a)

theorem signed_open_child_checked519 :
    DeclarationChecked (authoredRegistry openLowerDefinedCore519.current).constructors
      (authoredRegistry openLowerDefinedCore519.current).roles literalNullaryChildDecl518 := by
  have declared : GeneralDeclarativeWitnessClassifyVariance357.DeclarationReady
      (authoredRegistry openLowerDefinedCore519.current) literalNullaryChildDecl518 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨declared.signature,declared.identified,declared.produced,declared.outputOnly,declared.scopeOK,
    declared.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)

def signedOpenChildFrame519 : AuthoredBodyFrame393 openLowerDefinedCore519 literalPlainChild518 :=
  ⟨1,literalNullaryChildDecl518,rfl,List.mem_cons_self,
    signedOpenFrame519.placement,signedOpenFrame519.input⟩

def signedOpenChildHead519 : SourceHead openLowerDefinedCore519 literalPlainChild518 literalNullaryChildDecl518 :=
  .ordered signedOpenFrame519.input .nil

def signedOpenChildCandidate519 : AuthoredCandidate openLowerDefinedCore519 literalPlainChild518 literalNullaryChildDecl518 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    signed_open_child_checked519.signature,signedOpenChildHead519⟩
def signedOpenChildTape519 : CandidateTape openLowerDefinedCore519 literalPlainChild518
    (GeneralDeclarativeI65.visible openLowerDefinedCore519 literalPlainChild518) :=
  .next (.matched signedOpenChildCandidate519) .nil

def signedOpenChildEvent519 : Event signedOpenState519 literalPlainChild518 :=
  ⟨signedOpenChildFrame519,signedOpenChildHead519,fun i => Fin.elim0 i⟩

theorem signed_open_child_is_raw_safe519 : ¬ RootCycle signedOpenState519 literalPlainChild518 := by
  intro recur
  exact Bool.noConfusion (show false = true from
    (check_raw_demand_cycle_exact496 ..).mpr recur)

def signedOpenSelectedChild519 : SelectedEvent508 (p:=signedOpenProblem519) signedOpenChildEvent519 :=
  ⟨signedOpenChildTape519,⟨signed_open_child_is_raw_safe519,rfl,rfl⟩,
    ⟨signedOpenChildCandidate519,0,1,.here _ _,rfl,rfl⟩,rfl,rfl,
    ⟨signed_open_child_checked519,fun _ hn => False.elim (List.not_mem_nil hn)⟩,signed_open_child_is_raw_safe519⟩

def signedOpenChildren519 : List (PhysicalEvent509 signedOpenProblem519) :=
  [⟨literalPlainChild518,signedOpenChildEvent519,signedOpenSelectedChild519⟩]

def signedOpenBodyReceipt519 :=
  produceOpenSignedReceipt519 signedOpenProblem519 openLowerDefinedChecked519 openLowerDefinedPositions519
    openLowerDefinedRel519 onlyActualPlainTagVisit519

def checkedSignedFullBody519 (report : Checker408.Result) (code : ForestCode509) : Option Bool := do
  let (coords,receipt) ← signedOpenBodyReceipt519
  pure (checkOpenSignedPlainReport519 signedOpenLedger519 signedOpenCandidateReader519
    (readOriginalEventTable509 signedOpenChildren519) openLowerDefinedChecked519
    openLowerDefinedPositions519 openLowerDefinedRel519 coords onlyActualPlainTagVisit519 receipt report code)

theorem real_compiled_open_signed_receipt_reaches_the_literal_where_and_B6_output_without_a_point_fallback519 :
    checkedSignedFullBody519 literalExpectedReport518 literalWhereCode518 = some true := by decide +kernel

theorem the_signed_open_body_rejects_a_dropped_where_or_one_arm_instead_of_original_capture519 :
    checkedSignedFullBody519 literalExpectedReport518 .nil = some false ∧
    checkedSignedFullBody519
      {literalExpectedReport518 with writes := [{literalExpectedWrite518 with typedRhs := .node 0 [101,40,40,40] []}]}
      literalWhereCode518 = some false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
