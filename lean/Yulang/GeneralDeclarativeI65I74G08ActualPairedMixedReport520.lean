import Yulang.GeneralDeclarativeI65I74G08ReadyPairedReport520
import Yulang.GeneralDeclarativeI65I74G08ActualNestedGuardBoundary520

set_option maxHeartbeats 70000000
set_option maxRecDepth 55000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open GeneralDeclarations (DeclarationChecked)
open RetainedFull445 (FullProblem liftProblem)
open PreparedDeclarations463 (CheckedTable)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 B6MixedRhs401
  AuthoredCandidate CandidateTape SourceHead)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open CandidateTape485
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeWitnessOrigins350 (support visible_iff)
open ResidualScope508 (SelectedEvent508 PhysicalEvent509 ForestCode509 requestEq509 readOriginalEventTable509)
open OpenTail414 (check_raw_demand_cycle_exact496)

def pairedInnerB6Plan520 : B6MixedRhs401 nestedBoundaryCore520 false
    (normalize (bodyPattern literalPlainBody518)) := .binder 101 ()

def pairedInnerAtlas520 : B6OccurrenceAtlas401 nestedBoundaryCore520 :=
  ⟨fun q ord i body =>
    letI := requestEq509
    if q = literalPlainRequest518 ∧ ord = 1 ∧ i.val = 0 then
      if h : literalPlainBody518 = body then some (h ▸ pairedInnerB6Plan520) else none
    else none⟩

def pairedInnerState520 : I72.State := ⟨nestedBoundaryCore520,pairedInnerAtlas520⟩
def pairedInnerProblem520 : FullProblem := liftProblem ⟨pairedInnerState520,literalPlainRequest518⟩

def pairedInnerLedger520 : SourceLedger502 pairedInnerProblem520 where
  done := (· ∈ nestedSourceTable520.released)
  backed := support nestedSourceAttached520
  table := nestedSourceTable520
  frames := []
  tableAttached := ⟨nestedSourceAttached520⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff nestedSourceAttached520 e).symm

theorem nested_mixed_plain_is_ready_in_the_actual_registry520 :
    DeclarationReady (authoredRegistry nestedBoundaryCore520.current) literalPlainDecl518 := by
  open GeneralDeclarativeWitnessChecks349 in
    refine ⟨GeneralDeclarativeWitnessSignature349.checked_signature (by decide +kernel),
      identified (by decide +kernel),produced (by decide +kernel),output_only (by decide +kernel),
      scope_sound (by decide +kernel),GeneralDeclarativeWitnessModeDeclaration357.scoped_decl
        ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)),?_⟩
  intro cl there
  have specific : cl = literalPlainWhere518 := List.mem_singleton.mp there
  subst cl
  exact ⟨original_nonempty_head_also_has_the_unsubstituted_nullary_descent518 _ _,
    original_nonempty_head_dominates_a_nullary_where_for_every_substitution518 _ _⟩

theorem nested_actual_rival_is_ready_in_the_actual_registry520 :
    DeclarationReady (authoredRegistry nestedBoundaryCore520.current) nestedRivalDecl520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def pairedInnerChecked520 : CheckedTable nestedBoundaryCore520.current :=
  ⟨[literalPlainDecl518,nestedRivalDecl520],fun d member => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact nested_mixed_plain_is_ready_in_the_actual_registry520
    · exact nested_actual_rival_is_ready_in_the_actual_registry520⟩

def pairedInnerFrame520 : AuthoredBodyFrame393 nestedBoundaryCore520 literalPlainRequest518 :=
  ⟨1,literalPlainDecl518,rfl,by decide +kernel,literalPlainFrame518.placement,literalPlainFrame518.input⟩

def pairedInnerRequests520 (omitRival : Bool) :
    ExplicitOriginalRivalRequests520 pairedInnerProblem520 (PlainSourceRows518 pairedInnerLedger520) :=
  fun _ ord d _ =>
    if ord = 1 then
      (readPlainCandidateAtOriginalSlot518 (p:=pairedInnerProblem520) _ ord d pairedInnerFrame520
        nested_mixed_plain_is_ready_in_the_actual_registry520 mixedPlainReports519).map
          (fun winner => .inl (.matched (.wholePlain winner)))
    else if ord = 2 ∧ !omitRival then some (.inr ()) else none

def pairedInnerWirePermit520 (ord : Nat) (key : CandidateVisitKey485 4) : Bool :=
  decide (ord = 2 ∧ key = exactOpenTagKey519)

def pairedInnerActualReceipt520 :=
  produceOpenSignedReceipt519 pairedInnerProblem520 pairedInnerChecked520 openLowerDefinedPositions519
    openLowerDefinedRel519 pairedInnerWirePermit520

theorem the_nested_candidate_reuses_a_real_authorized_tag_visit_at_its_exact_raw_two_slot520 :
    (pairedInnerActualReceipt520.map fun (_,receipt) =>
      receipt.authoredTape.map (fun e => (e.1,e.2.visibleOrdinal,e.2.paths.map candidateVisitKey485))) =
      some [(1,0,[]),(2,1,[exactOpenTagKey519])] ∧
    (pairedInnerActualReceipt520.bind fun (coords,receipt) =>
      readOpenSignedRoster519 pairedInnerProblem520 pairedInnerChecked520 openLowerDefinedPositions519
        openLowerDefinedRel519 coords pairedInnerWirePermit520 receipt) = some [(1,false),(2,false)] := by
  decide +kernel

theorem the_paired_producer_reads_the_real_nested_leaf_instead_of_a_forged_outer_conflict520 :
    (produceReadyPairedNegative520 pairedInnerLedger520
      ((roster_cell_reads_exactly_its_two_original_slots485 pairedInnerProblem520 1 (2,nestedRivalDecl520)).mp
        (by decide +kernel))).map (fun x => x.key) = some genuineNestedClashKey520 := by
  decide +kernel

theorem actual_nested_off_role_child_is_checked520 :
    DeclarationChecked (authoredRegistry nestedBoundaryCore520.current).constructors
      (authoredRegistry nestedBoundaryCore520.current).roles literalNullaryChildDecl518 := by
  have declared : DeclarationReady (authoredRegistry nestedBoundaryCore520.current) literalNullaryChildDecl518 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨declared.signature,declared.identified,declared.produced,declared.outputOnly,declared.scopeOK,
    declared.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)

def pairedInnerChildFrame520 : AuthoredBodyFrame393 nestedBoundaryCore520 literalPlainChild518 :=
  ⟨0,literalNullaryChildDecl518,rfl,List.mem_cons_self,pairedInnerFrame520.placement,pairedInnerFrame520.input⟩

def pairedInnerChildHead520 : SourceHead nestedBoundaryCore520 literalPlainChild518 literalNullaryChildDecl518 :=
  .ordered pairedInnerChildFrame520.input .nil

def pairedInnerChildCandidate520 : AuthoredCandidate nestedBoundaryCore520 literalPlainChild518 literalNullaryChildDecl518 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    actual_nested_off_role_child_is_checked520.signature,pairedInnerChildHead520⟩

def pairedInnerChildTape520 : CandidateTape nestedBoundaryCore520 literalPlainChild518
    (GeneralDeclarativeI65.visible nestedBoundaryCore520 literalPlainChild518) :=
  .next (.matched pairedInnerChildCandidate520) .nil

def pairedInnerChildEvent520 : Event pairedInnerState520 literalPlainChild518 :=
  ⟨pairedInnerChildFrame520,pairedInnerChildHead520,fun i => Fin.elim0 i⟩

theorem paired_inner_child_is_raw_safe520 : ¬ RootCycle pairedInnerState520 literalPlainChild518 := by
  intro recur
  exact Bool.noConfusion (show false = true from (check_raw_demand_cycle_exact496 ..).mpr recur)

def pairedInnerChildSelected520 : SelectedEvent508 (p:=pairedInnerProblem520) pairedInnerChildEvent520 :=
  ⟨pairedInnerChildTape520,⟨paired_inner_child_is_raw_safe520,rfl,rfl⟩,
    ⟨pairedInnerChildCandidate520,0,0,.here _ _,rfl,rfl⟩,rfl,rfl,
    ⟨actual_nested_off_role_child_is_checked520,fun _ hn => False.elim (List.not_mem_nil hn)⟩,
    paired_inner_child_is_raw_safe520⟩

def pairedInnerChildren520 : List (PhysicalEvent509 pairedInnerProblem520) :=
  [⟨literalPlainChild518,pairedInnerChildEvent520,pairedInnerChildSelected520⟩]

def runActualPairedInnerReport520 (omitRival : Bool) (report : Checker408.Result) (fc : ForestCode509) :=
  pairedInnerActualReceipt520.map fun (coords,receipt) =>
    checkReadyPairedPlainReport520 pairedInnerLedger520 (pairedInnerRequests520 omitRival)
      (readOriginalEventTable509 pairedInnerChildren520) pairedInnerChecked520 openLowerDefinedPositions519
      openLowerDefinedRel519 coords pairedInnerWirePermit520 receipt report fc

theorem a_signed_same_outer_tag_rival_with_a_real_nested_miss_reaches_the_original_where_and_B6_write520 :
    runActualPairedInnerReport520 false literalOuterMixedReport520 literalWhereCode518 = some true ∧
    runActualPairedInnerReport520 true literalOuterMixedReport520 literalWhereCode518 = some false ∧
    runActualPairedInnerReport520 false literalOuterMixedReport520 .nil = some false ∧
    runActualPairedInnerReport520 false literalExpectedReport518 literalWhereCode518 = some false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
