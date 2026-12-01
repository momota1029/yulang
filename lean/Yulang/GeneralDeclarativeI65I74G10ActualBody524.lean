import Yulang.GeneralDeclarativeI65I74G10PlainReport524
import Yulang.GeneralDeclarativeI65I74G10MultiGuardedFixture524
import Yulang.GeneralDeclarativeI65I74G08ActualGuardedBody520

set_option maxHeartbeats 60000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open CandidateTape485
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open WholeMerge517 WholeMerge517.Fixture
open MergedAmbiguity522 (G09OriginalReader522)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredCandidate CandidateTape SourceHead B6MixedRhs401 B6OccurrenceAtlas401)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarations (DeclarationChecked)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open ResidualScope508 (requestEq509 SelectedEvent508 PhysicalEvent509 ForestCode509 readOriginalEventTable509)
open OpenTail414 (check_raw_demand_cycle_exact496)

def multiSourcePlan524 : B6MixedRhs401 multiGuardedCore524 false
    (normalize (bodyPattern literalPlainBody518)) := .binder 101 ()

def multiSourceAtlas524 : B6OccurrenceAtlas401 multiGuardedCore524 :=
  ⟨fun request raw output body =>
    letI := requestEq509
    if request = literalPlainRequest518 ∧ raw = 2 ∧ output.val = 0 then
      if h : literalPlainBody518 = body then some (h ▸ multiSourcePlan524) else none
    else none⟩
def multiSourceState524 : I72.State := ⟨multiGuardedCore524,multiSourceAtlas524⟩
def multiSourceProblem524 : FullProblem := liftProblem ⟨multiSourceState524,literalPlainRequest518⟩
def multiSourceLedger524 : SourceLedger502 multiSourceProblem524 where
  done := (· ∈ multiGuardedTable524.released)
  backed := support multiGuardedAttached524
  table := multiGuardedTable524
  frames := []
  tableAttached := ⟨multiGuardedAttached524⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff multiGuardedAttached524 e).symm

def multiSourceRequests524 (hole : Option Nat) : SourceRequest524 multiSourceLedger524 :=
  fun i raw d _ =>
    if hole = some i then none else if raw = 2 then
      (readPlainCandidateAtOriginalSlot518 (p := multiSourceProblem524) _ raw d multiGuardedFrame524
        multi_guarded_winner_is_ready_at_new_actual_ordinal524
        [({actualLocalWholeReport517 with declaration := 2},localWholePhysicalWitness517)]).map
        (fun a => .inl (.originalMatch (.wholePlain a)))
    else some (.inr ())
def multiSourceReader524 (hole : Option Nat) : G09OriginalReader522 multiSourceLedger524 :=
  readRequestedGuarded524 (multiSourceRequests524 hole)

theorem the_multi_rival_original_off_role_child_is_still_checked_at_raw_zero524 :
    DeclarationChecked (authoredRegistry multiGuardedCore524.current).constructors
      (authoredRegistry multiGuardedCore524.current).roles literalNullaryChildDecl518 := by
  have declared : DeclarationReady (authoredRegistry multiGuardedCore524.current) literalNullaryChildDecl518 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨declared.signature,declared.identified,declared.produced,declared.outputOnly,declared.scopeOK,
    declared.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)

def multiSourceChildFrame524 : AuthoredBodyFrame393 multiGuardedCore524 literalPlainChild518 :=
  ⟨0,literalNullaryChildDecl518,rfl,List.mem_cons_self,multiGuardedFrame524.placement,multiGuardedFrame524.input⟩
def multiSourceChildHead524 : SourceHead multiGuardedCore524 literalPlainChild518 literalNullaryChildDecl518 :=
  .ordered multiSourceChildFrame524.input .nil
def multiSourceChildCandidate524 : AuthoredCandidate multiGuardedCore524 literalPlainChild518 literalNullaryChildDecl518 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    the_multi_rival_original_off_role_child_is_still_checked_at_raw_zero524.signature,multiSourceChildHead524⟩
def multiSourceChildTape524 : CandidateTape multiGuardedCore524 literalPlainChild518
    (GeneralDeclarativeI65.visible multiGuardedCore524 literalPlainChild518) :=
  .next (.matched multiSourceChildCandidate524) .nil
def multiSourceChildEvent524 : Event multiSourceState524 literalPlainChild518 :=
  ⟨multiSourceChildFrame524,multiSourceChildHead524,fun i => Fin.elim0 i⟩

theorem the_real_where_child_has_no_raw_cycle524 : ¬ RootCycle multiSourceState524 literalPlainChild518 := by
  intro recur
  exact Bool.noConfusion (show false = true from (check_raw_demand_cycle_exact496 ..).mpr recur)

def multiSourceSelectedChild524 : SelectedEvent508 (p:=multiSourceProblem524) multiSourceChildEvent524 :=
  ⟨multiSourceChildTape524,⟨the_real_where_child_has_no_raw_cycle524,rfl,rfl⟩,
    ⟨multiSourceChildCandidate524,0,0,.here _ _,rfl,rfl⟩,rfl,rfl,
    ⟨the_multi_rival_original_off_role_child_is_still_checked_at_raw_zero524,
      fun _ hn => False.elim (List.not_mem_nil hn)⟩,the_real_where_child_has_no_raw_cycle524⟩
def multiSourceChildren524 : List (PhysicalEvent509 multiSourceProblem524) :=
  [⟨literalPlainChild518,multiSourceChildEvent524,multiSourceSelectedChild524⟩]

def multiSourceWrite524 : Check408.Write := {literalExpectedWrite518 with declarationOrdinal := 2}
def multiSourceReport524 : Checker408.Result :=
  {literalExpectedReport518 with writes := [multiSourceWrite524]}
def multiSourceRun524 (hole : Option Nat) (report : Checker408.Result) (wire : ForestCode509) : Option Bool := do
  let (coords,receipt) ← produceOpenSignedReceipt519 multiSourceProblem524 multiGuardedChecked524
    openLowerDefinedPositions519 openLowerDefinedRel519 outerPermission520
  pure (checkSignedG10PlainReport524 (multiSourceReader524 hole)
    (readOriginalEventTable509 multiSourceChildren524) multiGuardedChecked524 openLowerDefinedPositions519
    openLowerDefinedRel519 coords outerPermission520 receipt report wire)

theorem two_actual_negative_rivals_then_one_winner_emit_its_original_where_and_b6_output524 :
    multiSourceRun524 none multiSourceReport524 literalWhereCode518 = some true := by
  decide +kernel

theorem the_checked_report_rejects_borrowed_raw_address_child_omission_or_missing_rival524 :
    multiSourceRun524 (some 0) multiSourceReport524 literalWhereCode518 = some false ∧
    multiSourceRun524 (some 2) multiSourceReport524 literalWhereCode518 = some false ∧
    multiSourceRun524 none multiSourceReport524 .nil = some false ∧
    multiSourceRun524 none literalOuterMixedReport520 literalWhereCode518 = some false ∧
    multiSourceRun524 none
      {multiSourceReport524 with writes := [{multiSourceWrite524 with
        typedRhs := .node 0 [101,30,30,30] []}]} literalWhereCode518 = some false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
