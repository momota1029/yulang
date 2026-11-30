import Yulang.GeneralDeclarativeI65I74G12WherePostfit526
import Yulang.GeneralDeclarativeI65I74G12TwoPositionFixture526
import Yulang.GeneralDeclarativeI65I74G11ChildOutputFlowFixture525
import Yulang.GeneralDeclarativeI65I74G11ActualChildAtlas525

set_option maxHeartbeats 70000000
set_option maxRecDepth 62000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open WholeMerge517 WholeMerge517.Fixture
open OriginalExplicit525.Fixture
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open OriginalElection524
open MergedAmbiguity522 (G09OriginalReader522)
open GeneralDeclarations (Declaration DeclarationChecked Clause Equation)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 SourceHead AuthoredCandidate CandidateTape frameWhereKids400)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessOrigins350 (support visible_iff)
open RoutedNominalPoint456 (cov)
open ResidualScope508
open OpenTail414 (check_raw_demand_cycle_exact496)

def actualDefaultChildDecl526 : Declaration :=
  {actualChildOutDecl525 with associated := []}
def parentOutputReq526 : I72.Request :=
  {compoundRequest525 with demand :=
    {compoundRequest525.demand with outputs := [⟨76,80⟩,⟨77,81⟩,⟨78,83⟩]}}
def fullDefaultOutputBundle526 :=
  {compoundBundle525 with
    roles := ⟨0,[⟨7,2,[(76,none),(77,some (.var 0)),(78,some (.var 1))]⟩,
      ⟨8,0,[(88,some (.app 90 []))]⟩]⟩
    declarations := [actualDefaultChildDecl526,parentWithChildOutput525]}
def fullDefaultOutputEnv526 := (prepare fullDefaultOutputBundle526).get (by decide +kernel)
def fullDefaultOutputCore526 : GeneralDeclarativeI65.State :=
  {compoundCore525 with
    current := {compoundCore525.current with environment := fullDefaultOutputEnv526}
    modes := (List.range 91).map (fun n => if n = 20 then [cov] else [])}
def bothDefaultOutputState526 : I72.State := ⟨fullDefaultOutputCore526,⟨fun _ _ _ _ => none⟩⟩
def bothDefaultOutputProblem526 : FullProblem := liftProblem ⟨bothDefaultOutputState526,parentOutputReq526⟩

def parentDefaultOutputFrame526 : AuthoredBodyFrame393 fullDefaultOutputCore526 parentOutputReq526 :=
  ⟨1,parentWithChildOutput525,rfl,by decide +kernel,
    {compoundFrame525.placement with targets := fun _ _ => 89},compoundFrame525.input⟩

theorem actual_where_default_is_at_the_same_literal_child_request526 :
    frameWhereKids400 parentDefaultOutputFrame526 = [actualChildOutReq525] := rfl

theorem actual_parent_with_default_use_has_its_real_original_checked_frame526 :
    DeclarationReady (authoredRegistry fullDefaultOutputCore526.current) parentWithChildOutput525 := by
  open GeneralDeclarativeWitnessChecks349 in
    refine ⟨GeneralDeclarativeWitnessSignature349.checked_signature (by decide +kernel),
      identified (by decide +kernel),produced (by decide +kernel),output_only (by decide +kernel),
      scope_sound (by decide +kernel),GeneralDeclarativeWitnessModeDeclaration357.scoped_decl
        ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)),?_⟩
  intro cl present
  have particular : cl = actualWhereOutput525 := List.mem_singleton.mp present
  subst cl
  exact ⟨original_nonempty_head_also_has_the_unsubstituted_nullary_descent518 _ _,
    original_nonempty_head_dominates_a_nullary_where_for_every_substitution518 _ _⟩

def bothDefaultOutputLedger526 : SourceLedger502 bothDefaultOutputProblem526 where
  done := (· ∈ (frozenMixedTable521 true).released)
  backed := support (frozenMixedTableAttached521 true)
  table := frozenMixedTable521 true
  frames := []
  tableAttached := ⟨frozenMixedTableAttached521 true⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff (frozenMixedTableAttached521 true) e).symm
def bothDefaultOutputReader526 : G09OriginalReader522 bothDefaultOutputLedger526 :=
  readFromMixedFrameCatalogue524 bothDefaultOutputLedger526
    [⟨parentDefaultOutputFrame526,actual_parent_with_default_use_has_its_real_original_checked_frame526⟩]

def defaultChildOutputFrame526 : AuthoredBodyFrame393 fullDefaultOutputCore526 actualChildOutReq525 :=
  ⟨0,actualDefaultChildDecl526,rfl,List.mem_cons_self,parentDefaultOutputFrame526.placement,fun _ => ⟨0,0,0⟩⟩
theorem defaultChildOutputChecked526 :
    DeclarationChecked (authoredRegistry fullDefaultOutputCore526.current).constructors
      (authoredRegistry fullDefaultOutputCore526.current).roles actualDefaultChildDecl526 := by
  have d : DeclarationReady (authoredRegistry fullDefaultOutputCore526.current) actualDefaultChildDecl526 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨d.signature,d.identified,d.produced,d.outputOnly,d.scopeOK,d.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)

def defaultChildOutputCand526 : AuthoredCandidate fullDefaultOutputCore526 actualChildOutReq525 actualDefaultChildDecl526 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    defaultChildOutputChecked526.signature,.ordered defaultChildOutputFrame526.input .nil⟩
def defaultChildOutputTape526 : CandidateTape fullDefaultOutputCore526 actualChildOutReq525
    (GeneralDeclarativeI65.visible fullDefaultOutputCore526 actualChildOutReq525) :=
  .next (.matched defaultChildOutputCand526) .nil
theorem noDefaultChildOutputRawCycle526 : ¬RootCycle bothDefaultOutputState526 actualChildOutReq525 := by
  intro loop
  exact Bool.noConfusion (show false = true from (check_raw_demand_cycle_exact496 ..).mpr loop)

def fullDefaultChildOutputOriginal526 : PhysicalOriginalFrame509 bothDefaultOutputProblem526 :=
  ⟨actualChildOutReq525,⟨defaultChildOutputFrame526,defaultChildOutputTape526,
    ⟨noDefaultChildOutputRawCycle526,rfl,rfl⟩,⟨defaultChildOutputCand526,0,0,.here _ _,rfl,rfl⟩,
    rfl,defaultChildOutputChecked526,by intro n h; cases h⟩⟩

def expectedDefaultChildWrite526 : Check408.Write :=
  ⟨[710,0],0,0,⟨88,89⟩,.default 8 88 (.app 90 []),.node 4 [90] []⟩

def expectedActualParentChildDefaults526 : List Check408.Write :=
  [expectedFlow0Write525,{expectedExplicit526 with outputOrdinal := 1},
    {expectedDefault526 with outputOrdinal := 2},expectedDefaultChildWrite526]

def actualFullDefaultFlow526 (gate : Option PreElection485)
    (children : List (PhysicalOriginalFrame509 bothDefaultOutputProblem526)) : Option Checker408.Result :=
  emitOriginalAuthoredWhere526 bothDefaultOutputReader526 gate children

theorem real_selected_parent_and_where_child_compile_explicit_and_default_bodies_without_an_old_atlas526 :
    (realizeCheckedSelectedFrame509 fullDefaultChildOutputOriginal526.2).isSome = false ∧
    (actualFullDefaultFlow526 (some (.allSafe [1])) [fullDefaultChildOutputOriginal526]).map (fun r =>
      GeneralDeclarativeWitnessTree349.eqTree r.tree
        (GeneralDeclarativeWitnessTree349.dictionaryTree frozenMixedDictionary521) &&
      GeneralDeclarativeWitnessTree349.eqResult r.verdict (.selected frozenMixedDictionary521) &&
      WhereAssociated432.compareWrites432 r.writes expectedActualParentChildDefaults526) = some true ∧
    (actualFullDefaultFlow526 (some (.allSafe [1])) []).isSome = false ∧
    (actualFullDefaultFlow526 (some (.allSafe [0])) [fullDefaultChildOutputOriginal526]).isSome = false ∧
    (actualFullDefaultFlow526 (some (.recursive [1])) [fullDefaultChildOutputOriginal526]).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
