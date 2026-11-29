import Yulang.GeneralDeclarativeI65I74G08GuardedOpenBody520
import Yulang.GeneralDeclarativeI65I74G08ActualOuterRivalFixture520

set_option maxHeartbeats 48000000
set_option maxRecDepth 51000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredCandidate CandidateTape SourceHead)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarations (DeclarationChecked)
open ResidualScope508 (SelectedEvent508 PhysicalEvent509 ForestCode509 readOriginalEventTable509)
open OpenTail414 (check_raw_demand_cycle_exact496)

theorem the_actual_off_role_child_is_checked_at_raw_zero520 :
    DeclarationChecked (authoredRegistry outerMixedCore520.current).constructors
      (authoredRegistry outerMixedCore520.current).roles literalNullaryChildDecl518 := by
  have declared : GeneralDeclarativeWitnessClassifyVariance357.DeclarationReady
      (authoredRegistry outerMixedCore520.current) literalNullaryChildDecl518 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨declared.signature,declared.identified,declared.produced,declared.outputOnly,declared.scopeOK,
    declared.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)

def outerChildFrame520 : AuthoredBodyFrame393 outerMixedCore520 literalPlainChild518 :=
  ⟨0,literalNullaryChildDecl518,rfl,List.mem_cons_self,outerMixedFrame520.placement,outerMixedFrame520.input⟩

def outerChildHead520 : SourceHead outerMixedCore520 literalPlainChild518 literalNullaryChildDecl518 :=
  .ordered outerChildFrame520.input .nil

def outerChildCandidate520 : AuthoredCandidate outerMixedCore520 literalPlainChild518 literalNullaryChildDecl518 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    the_actual_off_role_child_is_checked_at_raw_zero520.signature,outerChildHead520⟩
def outerChildTape520 : CandidateTape outerMixedCore520 literalPlainChild518
    (GeneralDeclarativeI65.visible outerMixedCore520 literalPlainChild518) :=
  .next (.matched outerChildCandidate520) .nil

def outerChildEvent520 : Event outerMixedState520 literalPlainChild518 :=
  ⟨outerChildFrame520,outerChildHead520,fun i => Fin.elim0 i⟩

theorem outer_child_is_raw_safe520 : ¬ RootCycle outerMixedState520 literalPlainChild518 := by
  intro recur
  exact Bool.noConfusion (show false = true from (check_raw_demand_cycle_exact496 ..).mpr recur)

def outerSelectedChild520 : SelectedEvent508 (p:=outerMixedProblem520) outerChildEvent520 :=
  ⟨outerChildTape520,⟨outer_child_is_raw_safe520,rfl,rfl⟩,
    ⟨outerChildCandidate520,0,0,.here _ _,rfl,rfl⟩,rfl,rfl,
    ⟨the_actual_off_role_child_is_checked_at_raw_zero520,fun _ hn => False.elim (List.not_mem_nil hn)⟩,
    outer_child_is_raw_safe520⟩

def outerActualChildren520 : List (PhysicalEvent509 outerMixedProblem520) :=
  [⟨literalPlainChild518,outerChildEvent520,outerSelectedChild520⟩]

def literalOuterMixedWrite520 : Check408.Write := {literalExpectedWrite518 with declarationOrdinal := 1}
def literalOuterMixedReport520 : Checker408.Result :=
  {literalExpectedReport518 with writes := [literalOuterMixedWrite520]}

def runOuterMixedReport520 (packet : Option GuardedOuterWire520)
    (report : Checker408.Result) (code : ForestCode509) : Option Bool := do
  let (coords,receipt) ← actualOuterMixedReceipt520
  pure (checkGuardedOpenPlainReport520 outerMixedLedger520 (outerMixedCandidatePacket520 packet)
    (readOriginalEventTable509 outerActualChildren520) outerMixedChecked520 openLowerDefinedPositions519
    openLowerDefinedRel519 coords outerPermission520 receipt report code)

theorem a_real_mixed_nonpoint_roster_reaches_the_original_where_and_raw_one_literal_write520 :
    runOuterMixedReport520 (some exactOuterWire520) literalOuterMixedReport520 literalWhereCode518 = some true := by
  decide +kernel

theorem a_real_mixed_report_does_not_ignore_missing_rival_or_replace_child_ordinal_or_center520 :
    runOuterMixedReport520 none literalOuterMixedReport520 literalWhereCode518 = some false ∧
    runOuterMixedReport520 (some exactOuterWire520) literalOuterMixedReport520 .nil = some false ∧
    runOuterMixedReport520 (some exactOuterWire520) literalExpectedReport518 literalWhereCode518 = some false ∧
    runOuterMixedReport520 (some exactOuterWire520)
      {literalOuterMixedReport520 with writes := [{literalOuterMixedWrite520 with
        typedRhs := .node 0 [101,30,30,30] []}]} literalWhereCode518 = some false := by
  decide +kernel

def falseLowerOuterWire520 : GuardedOuterWire520 :=
  ⟨{exactOuterKey520 with originalSite := 10, equation := PlainMerged416.variantRow416 10 fixtureTag517 30},0,[]⟩

theorem a_rival_cannot_be_marked_from_lower_unknown_support_wrong_position_or_swapped_roles520 :
    (selectedOuterMixed520 (some {exactOuterWire520 with sourceOrdinal := 0})).isSome = false ∧
    (selectedOuterMixed520 (some {exactOuterWire520 with sourceOrdinal := 2})).isSome = false ∧
    (selectedOuterMixed520 (some {exactOuterWire520 with token := [0]})).isSome = false ∧
    (selectedOuterMixed520 (some {exactOuterWire520 with key := {exactOuterKey520 with ordinal := 1}})).isSome = false ∧
    (selectedOuterMixed520 (some {exactOuterWire520 with key := {exactOuterKey520 with
      originalArgument := (10,10,10)}})).isSome = false ∧
    (selectedOuterMixed520 (some falseLowerOuterWire520)).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
