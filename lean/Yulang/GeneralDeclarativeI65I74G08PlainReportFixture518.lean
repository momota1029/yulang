import Yulang.GeneralDeclarativeI65I74G08PlainOnlyReport518
import Yulang.GeneralDeclarativeI65I74G08LiteralWhereFixture518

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

def literalPlainBacking518 : Supported literalPlainCore518.current.ordinary (fun _ => False) where
  derivesFrom e
    | .source => e ∈ wholeFixtureRows517
    | .output _ => False
  ordinary := by
    intro e origin h
    cases origin with
    | source => exact h
    | output _ => exact False.elim h

def literalPlainLedger518 : SourceLedger502 literalPlainProblem518 where
  done := fun _ => False
  backed := literalPlainBacking518
  table := ⟨wholeFixtureRows517,[],[]⟩
  frames := []
  tableAttached := ⟨⟨fun _ h => h,fun _ h => False.elim (List.not_mem_nil h)⟩⟩
  released := by intro _ h; cases h
  visible := by
    intro e
    change e ∈ wholeFixtureRows517 ↔ _
    show e ∈ wholeFixtureRows517 ↔
      e ∈ (GeneralDeclarativeOrigins321.restriction literalPlainBacking518).equations
    rw [backed_iff literalPlainBacking518 e]
    exact ⟨fun h => ⟨.source,h,.source⟩,fun ⟨_,h,k⟩ => by
      cases k with
      | source => exact h
      | completed bad => exact False.elim bad⟩

def literalPlainCandidateReader518 : OriginalCandidateReader518 literalPlainProblem518
    (PlainSourceRows518 literalPlainLedger518) :=
  fun _ ord d _ =>
    (readPlainCandidateAtOriginalSlot518 (p:=literalPlainProblem518) _ ord d literalPlainFrame518
      literal_plain_declaration_is_ready_in_source_scope_even_with_a_nullary_where518
      [(actualLocalWholeReport517,localWholePhysicalWitness517)]).map fun a =>
        .matched (.wholePlain a)

theorem literal_child_checked518 :
    DeclarationChecked (authoredRegistry literalPlainCore518.current).constructors
      (authoredRegistry literalPlainCore518.current).roles literalNullaryChildDecl518 := by
  have declared : GeneralDeclarativeWitnessClassifyVariance357.DeclarationReady
      (authoredRegistry literalPlainCore518.current) literalNullaryChildDecl518 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨declared.signature,declared.identified,declared.produced,declared.outputOnly,declared.scopeOK,
    declared.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)

def literalChildFrame518 : AuthoredBodyFrame393 literalPlainCore518 literalPlainChild518 :=
  ⟨1,literalNullaryChildDecl518,rfl,List.mem_cons_self,
    literalPlainFrame518.placement,literalPlainFrame518.input⟩

def literalChildHead518 : SourceHead literalPlainCore518 literalPlainChild518 literalNullaryChildDecl518 :=
  .ordered literalPlainFrame518.input .nil

def literalChildCandidate518 : AuthoredCandidate literalPlainCore518 literalPlainChild518 literalNullaryChildDecl518 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    literal_child_checked518.signature,literalChildHead518⟩
def literalChildTape518 : CandidateTape literalPlainCore518 literalPlainChild518
    (GeneralDeclarativeI65.visible literalPlainCore518 literalPlainChild518) :=
  .next (.matched literalChildCandidate518) .nil

def literalChildEvent518 : Event literalPlainState518 literalPlainChild518 :=
  ⟨literalChildFrame518,literalChildHead518,fun i => Fin.elim0 i⟩

theorem literal_child_is_raw_safe518 : ¬ RootCycle literalPlainState518 literalPlainChild518 := by
  intro recur
  exact Bool.noConfusion (show false = true from
    (check_raw_demand_cycle_exact496 ..).mpr recur)

def literalSelectedChild518 : SelectedEvent508 (p:=literalPlainProblem518) literalChildEvent518 :=
  ⟨literalChildTape518,⟨literal_child_is_raw_safe518,rfl,rfl⟩,
    ⟨literalChildCandidate518,0,1,.here _ _,rfl,rfl⟩,rfl,rfl,
    ⟨literal_child_checked518,fun _ hn => False.elim (List.not_mem_nil hn)⟩,literal_child_is_raw_safe518⟩

def literalOldChildren518 : List (PhysicalEvent509 literalPlainProblem518) :=
  [⟨literalPlainChild518,literalChildEvent518,literalSelectedChild518⟩]

def literalWhereCode518 : ForestCode509 := .cons (.node 0 .nil) .nil
def literalNewDictionary518 : Dictionary := .node 81 [.node 82 []]
def literalExpectedWrite518 : Check408.Write :=
  ⟨[710],0,0,⟨76,80⟩,literalPlainBody518,.node 0 [101,30,31,32] []⟩

def literalExpectedReport518 : Checker408.Result :=
  ⟨dictionaryTree literalNewDictionary518,.selected literalNewDictionary518,[literalExpectedWrite518]⟩

theorem actual_plain_election_with_a_real_where_produces_the_exact_dictionary_and_associated_write518 :
    checkPlainOnlyRootReport518 literalPlainLedger518 literalPlainCandidateReader518
      (readOriginalEventTable509 literalOldChildren518) literalExpectedReport518 literalWhereCode518 = true := by
  decide +kernel

theorem deleting_the_actual_where_swapping_a_child_or_replacing_the_Typed_B6_row_refuses_the_report518 :
    checkPlainOnlyRootReport518 literalPlainLedger518 literalPlainCandidateReader518
      (readOriginalEventTable509 literalOldChildren518) literalExpectedReport518 .nil = false ∧
    checkPlainOnlyRootReport518 literalPlainLedger518 literalPlainCandidateReader518
      (readOriginalEventTable509 literalOldChildren518) literalExpectedReport518 (.cons (.node 1 .nil) .nil) = false ∧
    checkPlainOnlyRootReport518 literalPlainLedger518 literalPlainCandidateReader518
      (readOriginalEventTable509 literalOldChildren518)
      {literalExpectedReport518 with writes := [{literalExpectedWrite518 with typedRhs := .node 0 [101,40,40,40] []}]}
      literalWhereCode518 = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
