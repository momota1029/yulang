import Yulang.GeneralDeclarativeI65I74G08NormalizedActualBody521
import Yulang.GeneralDeclarativeI65I74G08NonpointNominalFixture521

set_option maxHeartbeats 65000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 B6MixedRhs401)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare catalog)
open GeneralDeclarativeWitnessDeclaredState357 (observed authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open GeneralDeclarativeWitnessReifiedViews357 (modelViews models_extend)
open GeneralDeclarativeWitnessJoinedFixture357 (head)
open GeneralDeclarations (Declaration)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open ResidualScope508 (requestEq509)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open CommonNominalFullCarrier (subtype_refl)

def frozenMixedSecondDef521 : GeneralDeclarations.Equation := ⟨207,77,.var 32⟩
def frozenMixedSecondBody521 : Body := .explicit frozenMixedSecondDef521

def frozenMixedDecl521 : Declaration := ⟨91,7,
  [authoredPlainTagTree517 fixtureTag517 threeBinderTree517,head],
  [literalPlainWhere518],[literalPlainDefinition518,frozenMixedSecondDef521],[]⟩

def frozenMixedBundle521 : InputBundle := ⟨⟨.absent,catalog⟩,⟨.absent,catalog⟩,
  ⟨0,[⟨7,2,[(76,none),(77,none)]⟩,⟨8,0,[]⟩]⟩,[literalNullaryChildDecl518,frozenMixedDecl521]⟩

def frozenMixedEnv521 := (prepare frozenMixedBundle521).get (by decide +kernel)

def frozenMixedCore521 : GeneralDeclarativeI65.State := {normalizedPlainCore521 with current :=
  ⟨frozenMixedEnv521,⟨⟨[],[(22,20),(20,23),(61,70),(70,62),(63,70),(70,64)]⟩,normalizedPlainRows521⟩,
    [observed 22 13 20 61,observed 20 13 20 70,observed 23 13 20 62]⟩}

def frozenMixedRequest521 : I72.Request := ⟨[710],⟨7,[⟨10,11,12⟩,⟨22,20,23⟩],[⟨76,80⟩,⟨77,81⟩]⟩⟩

def frozenMixedInput521 (n : Nat) : Capture :=
  if n = 31 then ⟨61,70,62⟩ else if n = 32 then ⟨63,70,64⟩
  else twoIndependentBodyCaptures518 n

def frozenMixedFrame521 : AuthoredBodyFrame393 frozenMixedCore521 frozenMixedRequest521 :=
  ⟨1,frozenMixedDecl521,rfl,by decide +kernel,normalizedParentFrame521.placement,frozenMixedInput521⟩

def frozenMixedAtlas521 : B6OccurrenceAtlas401 frozenMixedCore521 :=
  ⟨fun q ord i body =>
    letI := requestEq509
    if q = frozenMixedRequest521 ∧ ord = 1 then
      if first : literalPlainBody518 = body then
        if i.val = 0 then some (first ▸ (show B6MixedRhs401 _ false
          (normalize (bodyPattern literalPlainBody518)) from .binder 101 ())) else none
      else if second : frozenMixedSecondBody521 = body then
        if i.val = 1 then some (second ▸ (show B6MixedRhs401 _ false
          (normalize (bodyPattern frozenMixedSecondBody521)) from .binder 32 ())) else none
      else none
    else none⟩

def frozenMixedState521 : I72.State := ⟨frozenMixedCore521,frozenMixedAtlas521⟩
def frozenMixedProblem521 : FullProblem := liftProblem ⟨frozenMixedState521,frozenMixedRequest521⟩

def frozenMixedTable521 (known : Bool) : Table := normalizedPlainTable521 known
def frozenMixedTableAttached521 (known : Bool) : Attached frozenMixedCore521.current.ordinary (frozenMixedTable521 known) :=
  (attach _ _).get (by cases known <;> decide +kernel)

def frozenMixedLedger521 (known : Bool) : SourceLedger502 frozenMixedProblem521 where
  done := (· ∈ (frozenMixedTable521 known).released)
  backed := support (frozenMixedTableAttached521 known)
  table := frozenMixedTable521 known
  frames := []
  tableAttached := ⟨frozenMixedTableAttached521 known⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff (frozenMixedTableAttached521 known) e).symm

def mixedNativeReport521 : G08NominalReport521 :=
  ⟨0,1,1,frozenMixedRequest521.occurrence,13,20,[(31,70),(32,70)]⟩

def mixedFrozenPackets521 : List FrozenGroupWire521 :=
  [(.inl normalizedFixedPlainReport521,[30,31,32,0]),(.inr mixedNativeReport521,[31,32,61,70,62])]

def runMixedFrozenTape521 (known : Bool) (w : List FrozenGroupWire521) : Bool :=
  (readOrderedFrozenGroups521 (frozenMixedLedger521 known) frozenMixedFrame521 0 0 w).isSome

theorem the_same_authored_frame_reads_plain_then_nonpoint_native_in_the_actual_argument_order521 :
    runMixedFrozenTape521 true mixedFrozenPackets521 = true ∧
    runMixedFrozenTape521 true mixedFrozenPackets521.reverse = false ∧
    runMixedFrozenTape521 false mixedFrozenPackets521 = false ∧
    runMixedFrozenTape521 true
      [(.inl normalizedFixedPlainReport521,[30,31,32,0]),(.inr mixedNativeReport521,[31,32,70,70,70])] = false := by
  decide +kernel


open GeneralDeclarativeI65 (AuthoredCandidate CandidateTape SourceHead)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)
open CommonRoleOutermostResolver (Dictionary)
open GeneralDeclarations (DeclarationChecked)
open ResidualScope508 (SelectedEvent508 PhysicalEvent509 readOriginalEventTable509 ForestCode509)
open OpenTail414 (check_raw_demand_cycle_exact496)

theorem frozen_mixed_parent_is_a_real_ready_source_declaration521 :
    DeclarationReady (authoredRegistry frozenMixedCore521.current) frozenMixedDecl521 := by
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

theorem frozen_mixed_child_keeps_its_original_checked_declaration521 :
    DeclarationChecked (authoredRegistry frozenMixedCore521.current).constructors
      (authoredRegistry frozenMixedCore521.current).roles literalNullaryChildDecl518 := by
  have declared : GeneralDeclarativeWitnessClassifyVariance357.DeclarationReady
      (authoredRegistry frozenMixedCore521.current) literalNullaryChildDecl518 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨declared.signature,declared.identified,declared.produced,declared.outputOnly,declared.scopeOK,
    declared.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)

def frozenMixedChildFrame521 : AuthoredBodyFrame393 frozenMixedCore521 literalPlainChild518 :=
  ⟨0,literalNullaryChildDecl518,rfl,List.mem_cons_self,frozenMixedFrame521.placement,frozenMixedFrame521.input⟩
def frozenMixedChildHead521 : SourceHead frozenMixedCore521 literalPlainChild518 literalNullaryChildDecl518 :=
  .ordered frozenMixedChildFrame521.input .nil
def frozenMixedChildCand521 : AuthoredCandidate frozenMixedCore521 literalPlainChild518 literalNullaryChildDecl518 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    frozen_mixed_child_keeps_its_original_checked_declaration521.signature,frozenMixedChildHead521⟩
def frozenMixedChildTape521 : CandidateTape frozenMixedCore521 literalPlainChild518
    (GeneralDeclarativeI65.visible frozenMixedCore521 literalPlainChild518) :=
  .next (.matched frozenMixedChildCand521) .nil
def frozenMixedChildEvent521 : Event frozenMixedState521 literalPlainChild518 :=
  ⟨frozenMixedChildFrame521,frozenMixedChildHead521,fun i => Fin.elim0 i⟩
theorem frozen_mixed_child_does_not_hide_raw_K2_behind_its_parent521 : ¬RootCycle frozenMixedState521 literalPlainChild518 := by
  intro bad
  exact Bool.noConfusion (show false = true from (check_raw_demand_cycle_exact496 ..).mpr bad)
def frozenMixedSelectedChild521 : SelectedEvent508 (p:=frozenMixedProblem521) frozenMixedChildEvent521 :=
  ⟨frozenMixedChildTape521,⟨frozen_mixed_child_does_not_hide_raw_K2_behind_its_parent521,rfl,rfl⟩,
    ⟨frozenMixedChildCand521,0,0,.here _ _,rfl,rfl⟩,rfl,rfl,
    ⟨frozen_mixed_child_keeps_its_original_checked_declaration521,fun _ hn => False.elim (List.not_mem_nil hn)⟩,
    frozen_mixed_child_does_not_hide_raw_K2_behind_its_parent521⟩
def frozenMixedPhysicalChildren521 : List (PhysicalEvent509 frozenMixedProblem521) :=
  [⟨literalPlainChild518,frozenMixedChildEvent521,frozenMixedSelectedChild521⟩]

def frozenMixedDictionary521 : Dictionary := .node 91 [.node 82 []]
def frozenMixedWrite2_521 : Check408.Write :=
  ⟨[710],1,1,⟨77,81⟩,frozenMixedSecondBody521,.node 0 [32,63,70,64] []⟩
def frozenMixedExpectedReport521 : Checker408.Result :=
  ⟨dictionaryTree frozenMixedDictionary521,.selected frozenMixedDictionary521,
    [literalOuterMixedWrite520,frozenMixedWrite2_521]⟩

def runFrozenMixedReport521 (known : Bool) (w : List FrozenGroupWire521)
    (r : Checker408.Result) (fc : ForestCode509) : Bool :=
  checkFrozenGroupBodyReport521 (frozenMixedLedger521 known) frozenMixedFrame521
    frozen_mixed_parent_is_a_real_ready_source_declaration521.identified 0 w
    (readOriginalEventTable509 frozenMixedPhysicalChildren521) r fc

theorem a_real_frozen_mixed_frame_emits_one_where_child_and_both_original_B6_rows521 :
    runFrozenMixedReport521 true mixedFrozenPackets521 frozenMixedExpectedReport521 literalWhereCode518 = true ∧
    runFrozenMixedReport521 true mixedFrozenPackets521.reverse frozenMixedExpectedReport521 literalWhereCode518 = false ∧
    runFrozenMixedReport521 true (mixedFrozenPackets521.take 1) frozenMixedExpectedReport521 literalWhereCode518 = false ∧
    runFrozenMixedReport521 true mixedFrozenPackets521 frozenMixedExpectedReport521 .nil = false ∧
    runFrozenMixedReport521 true mixedFrozenPackets521
      {frozenMixedExpectedReport521 with writes := frozenMixedExpectedReport521.writes.reverse} literalWhereCode518 = false := by
  decide +kernel

theorem the_nonpoint_native_write_cannot_borrow_the_observation_bounds_or_use_the_plain_source521 :
    runFrozenMixedReport521 true mixedFrozenPackets521 {frozenMixedExpectedReport521 with writes :=
      [literalOuterMixedWrite520,{frozenMixedWrite2_521 with typedRhs := .node 0 [32,61,70,62] []}]} literalWhereCode518 = false ∧
    runFrozenMixedReport521 true mixedFrozenPackets521 {frozenMixedExpectedReport521 with writes :=
      [literalOuterMixedWrite520,{frozenMixedWrite2_521 with typedRhs := .node 0 [101,30,31,32] []}]} literalWhereCode518 = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
