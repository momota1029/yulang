import Yulang.GeneralDeclarativeI65I74G11CompoundActualSource525
import Yulang.GeneralDeclarativeI65I74G10ActualMixedEmission524

set_option maxHeartbeats 66000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open WholeMerge517 WholeMerge517.Fixture
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open OriginalElection524
open MergedAmbiguity522 (G09OriginalReader522)
open GeneralDeclarations (DeclarationChecked)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 SourceHead AuthoredCandidate CandidateTape)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessOrigins350 (support visible_iff)
open ResidualScope508 (PhysicalOriginalFrame509)
open OpenTail414 (check_raw_demand_cycle_exact496)

def compoundNoAtlasState525 : I72.State := ⟨compoundCore525,⟨fun _ _ _ _ => none⟩⟩
def compoundNoAtlasProblem525 : FullProblem := liftProblem ⟨compoundNoAtlasState525,compoundRequest525⟩

def compoundNoAtlasLedger525 (known : Bool) : SourceLedger502 compoundNoAtlasProblem525 where
  done := (· ∈ (frozenMixedTable521 known).released)
  backed := support (frozenMixedTableAttached521 known)
  table := frozenMixedTable521 known
  frames := []
  tableAttached := ⟨frozenMixedTableAttached521 known⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff (frozenMixedTableAttached521 known) e).symm

theorem actual_compound_declaration_is_checked_at_the_original_grouped_head525 :
    DeclarationReady (authoredRegistry compoundCore525.current) compoundDecl525 := by
  open GeneralDeclarativeWitnessChecks349 in
    refine ⟨GeneralDeclarativeWitnessSignature349.checked_signature (by decide +kernel),
      compound_decl_is_identified525,produced (by decide +kernel),output_only (by decide +kernel),
      scope_sound (by decide +kernel),GeneralDeclarativeWitnessModeDeclaration357.scoped_decl
        ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)),?_⟩
  intro cl there
  have specific : cl = literalPlainWhere518 := List.mem_singleton.mp there
  subst cl
  exact ⟨original_nonempty_head_also_has_the_unsubstituted_nullary_descent518 _ _,
    original_nonempty_head_dominates_a_nullary_where_for_every_substitution518 _ _⟩

def actualCompoundFrameInput525 : PlainFrameInput524 compoundNoAtlasProblem525 :=
  ⟨compoundFrame525,actual_compound_declaration_is_checked_at_the_original_grouped_head525⟩

def compoundHeadReader525 (known : Bool) : G09OriginalReader522 (compoundNoAtlasLedger525 known) :=
  readFromMixedFrameCatalogue524 (compoundNoAtlasLedger525 known) [actualCompoundFrameInput525]

def compoundChildFrame525 : AuthoredBodyFrame393 compoundCore525 literalPlainChild518 :=
  ⟨0,literalNullaryChildDecl518,rfl,List.mem_cons_self,compoundFrame525.placement,compoundFrame525.input⟩
def compoundChildHead525 : SourceHead compoundCore525 literalPlainChild518 literalNullaryChildDecl518 :=
  .ordered compoundChildFrame525.input .nil

theorem compound_child_is_the_original_checked_nullary_declaration525 :
    DeclarationChecked (authoredRegistry compoundCore525.current).constructors
      (authoredRegistry compoundCore525.current).roles literalNullaryChildDecl518 := by
  have declared : DeclarationReady (authoredRegistry compoundCore525.current) literalNullaryChildDecl518 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨declared.signature,declared.identified,declared.produced,declared.outputOnly,declared.scopeOK,
    declared.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)

def compoundChildCand525 : AuthoredCandidate compoundCore525 literalPlainChild518 literalNullaryChildDecl518 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    compound_child_is_the_original_checked_nullary_declaration525.signature,compoundChildHead525⟩

def compoundChildTape525 : CandidateTape compoundCore525 literalPlainChild518
    (GeneralDeclarativeI65.visible compoundCore525 literalPlainChild518) :=
  .next (.matched compoundChildCand525) .nil

theorem raw_child_K2_is_absent_in_the_same_compound_source525 : ¬ RootCycle compoundNoAtlasState525 literalPlainChild518 := by
  intro bad
  exact Bool.noConfusion (show false = true from (check_raw_demand_cycle_exact496 ..).mpr bad)

def originalCompoundChild525 : PhysicalOriginalFrame509 compoundNoAtlasProblem525 :=
  ⟨literalPlainChild518,⟨compoundChildFrame525,compoundChildTape525,
    ⟨raw_child_K2_is_absent_in_the_same_compound_source525,rfl,rfl⟩,
    ⟨compoundChildCand525,0,0,.here _ _,rfl,rfl⟩,rfl,
    compound_child_is_the_original_checked_nullary_declaration525,by intro n h; cases h⟩⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
