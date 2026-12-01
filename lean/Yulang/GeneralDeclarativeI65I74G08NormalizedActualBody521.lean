import Yulang.GeneralDeclarativeI65I74G08FrozenGroupBody521
import Yulang.GeneralDeclarativeI65I74G08NormalizedPlainFixture521
import Yulang.GeneralDeclarativeI65I74G08ActualGuardedBody520

set_option maxHeartbeats 58000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 B6MixedRhs401
  AuthoredCandidate CandidateTape SourceHead)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarations (DeclarationChecked)
open ResidualScope508 (requestEq509 SelectedEvent508 PhysicalEvent509 readOriginalEventTable509 ForestCode509)
open OpenTail414 (check_raw_demand_cycle_exact496)

def normalizedBodyPlan521 : B6MixedRhs401 normalizedPlainCore521 false
    (normalize (bodyPattern literalPlainBody518)) := .binder 101 ()

def normalizedBodyAtlas521 : B6OccurrenceAtlas401 normalizedPlainCore521 :=
  ⟨fun q ord i body =>
    letI := requestEq509
    if q = literalPlainRequest518 ∧ ord = 1 ∧ i.val = 0 then
      if spelling : literalPlainBody518 = body then some (spelling ▸ normalizedBodyPlan521) else none
    else none⟩

def normalizedBodyState521 : I72.State := ⟨normalizedPlainCore521,normalizedBodyAtlas521⟩
def normalizedBodyProblem521 : FullProblem := liftProblem ⟨normalizedBodyState521,literalPlainRequest518⟩

def normalizedBodyLedger521 (known : Bool) : SourceLedger502 normalizedBodyProblem521 where
  done := (normalizedPlainLedger521 known).done
  backed := (normalizedPlainLedger521 known).backed
  table := (normalizedPlainLedger521 known).table
  frames := []
  tableAttached := (normalizedPlainLedger521 known).tableAttached
  released := (normalizedPlainLedger521 known).released
  visible := (normalizedPlainLedger521 known).visible

def normalizedParentFrame521 : AuthoredBodyFrame393 normalizedPlainCore521 literalPlainRequest518 :=
  ⟨1,literalPlainDecl518,rfl,by decide +kernel,literalPlainFrame518.placement,literalPlainFrame518.input⟩

theorem normalized_child_keeps_the_original_checked_declaration521 :
    DeclarationChecked (authoredRegistry normalizedPlainCore521.current).constructors
      (authoredRegistry normalizedPlainCore521.current).roles literalNullaryChildDecl518 :=
  the_actual_off_role_child_is_checked_at_raw_zero520

def normalizedChildFrame521 : AuthoredBodyFrame393 normalizedPlainCore521 literalPlainChild518 :=
  ⟨0,literalNullaryChildDecl518,rfl,List.mem_cons_self,normalizedParentFrame521.placement,normalizedParentFrame521.input⟩

def normalizedChildHead521 : SourceHead normalizedPlainCore521 literalPlainChild518 literalNullaryChildDecl518 :=
  .ordered normalizedChildFrame521.input .nil

def normalizedChildCand521 : AuthoredCandidate normalizedPlainCore521 literalPlainChild518 literalNullaryChildDecl518 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    normalized_child_keeps_the_original_checked_declaration521.signature,normalizedChildHead521⟩

def normalizedChildTape521 : CandidateTape normalizedPlainCore521 literalPlainChild518
    (GeneralDeclarativeI65.visible normalizedPlainCore521 literalPlainChild518) :=
  .next (.matched normalizedChildCand521) .nil

def normalizedChildEvent521 : Event normalizedBodyState521 literalPlainChild518 :=
  ⟨normalizedChildFrame521,normalizedChildHead521,fun i => Fin.elim0 i⟩

theorem normalized_child_does_not_hide_raw_K2_behind_its_parent521 : ¬RootCycle normalizedBodyState521 literalPlainChild518 := by
  intro bad
  exact Bool.noConfusion (show false = true from (check_raw_demand_cycle_exact496 ..).mpr bad)

def normalizedChildSelected521 : SelectedEvent508 (p:=normalizedBodyProblem521) normalizedChildEvent521 :=
  ⟨normalizedChildTape521,⟨normalized_child_does_not_hide_raw_K2_behind_its_parent521,rfl,rfl⟩,
    ⟨normalizedChildCand521,0,0,.here _ _,rfl,rfl⟩,rfl,rfl,
    ⟨normalized_child_keeps_the_original_checked_declaration521,fun _ hn => False.elim (List.not_mem_nil hn)⟩,
    normalized_child_does_not_hide_raw_K2_behind_its_parent521⟩

def normalizedChildren521 : List (PhysicalEvent509 normalizedBodyProblem521) :=
  [⟨literalPlainChild518,normalizedChildEvent521,normalizedChildSelected521⟩]

def normalizedGroupPackets521 : List FrozenGroupWire521 :=
  [(.inl normalizedFixedPlainReport521,[30,31,32,0])]

def actualNormalizedBodyCheck521 (known : Bool) (w : List FrozenGroupWire521)
    (report : Checker408.Result) (fc : ForestCode509) : Bool :=
  checkFrozenGroupBodyReport521 (normalizedBodyLedger521 known) normalizedParentFrame521
    outer_mixed_plain_ready_at_its_actual_raw_slot520.identified 0 w
    (readOriginalEventTable509 normalizedChildren521) report fc

theorem deleting_the_syntactic_join_does_not_lose_the_original_typed_body_or_where_when_source_views_are_complete521 :
    actualNormalizedBodyCheck521 true normalizedGroupPackets521 literalOuterMixedReport520 literalWhereCode518 = true ∧
      actualNormalizedBodyCheck521 false normalizedGroupPackets521 literalOuterMixedReport520 literalWhereCode518 = false ∧
      actualNormalizedBodyCheck521 true [] literalOuterMixedReport520 literalWhereCode518 = false ∧
      actualNormalizedBodyCheck521 true normalizedGroupPackets521 literalOuterMixedReport520 .nil = false ∧
      actualNormalizedBodyCheck521 true normalizedGroupPackets521 literalExpectedReport518 literalWhereCode518 = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
