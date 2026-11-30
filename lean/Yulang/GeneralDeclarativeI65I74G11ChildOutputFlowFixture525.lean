import Yulang.GeneralDeclarativeI65I74G11ComputedChildReport525
import Yulang.GeneralDeclarativeI65I74G11ActualChildAtlas525

set_option maxHeartbeats 70000000
set_option maxRecDepth 62000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open WholeMerge517 WholeMerge517.Fixture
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

def actualWhereOutput525 : Clause := ⟨204,8,[],[⟨510,88,.var 444⟩]⟩
def parentReadsChildOutput525 : Equation := ⟨206,76,.var 444⟩
def parentWithChildOutput525 : Declaration :=
  {compoundDecl525 with
    requirements := [actualWhereOutput525]
    associated := [parentReadsChildOutput525,compoundSecondEquation525]
    outputBinders := [⟨444,204,510⟩]}
def fullOutputBundle525 :=
  {compoundBundle525 with
    roles := ⟨0,[⟨7,2,[(76,none),(77,none)]⟩,⟨8,0,[(88,none)]⟩]⟩
    declarations := [actualChildOutDecl525,parentWithChildOutput525]}
def fullOutputEnv525 := (prepare fullOutputBundle525).get (by decide +kernel)
def fullOutputCore525 : GeneralDeclarativeI65.State :=
  {compoundCore525 with
    current := {compoundCore525.current with environment := fullOutputEnv525}
    modes := (List.range 91).map (fun n => if n = 20 then [cov] else [])}
def bothOutputState525 : I72.State := ⟨fullOutputCore525,⟨fun _ _ _ _ => none⟩⟩
def bothOutputProblem525 : FullProblem := liftProblem ⟨bothOutputState525,compoundRequest525⟩

def parentFrameWithChildOutput525 : AuthoredBodyFrame393 fullOutputCore525 compoundRequest525 :=
  ⟨1,parentWithChildOutput525,rfl,by decide +kernel,
    {compoundFrame525.placement with targets := fun _ _ => 89},compoundFrame525.input⟩

theorem actual_where_output_is_the_original_child_request_not_a_new_target525 :
    frameWhereKids400 parentFrameWithChildOutput525 = [actualChildOutReq525] := rfl

theorem actual_parent_with_output_using_child_is_ready_at_its_original_source525 :
    DeclarationReady (authoredRegistry fullOutputCore525.current) parentWithChildOutput525 := by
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

def bothOutputLedger525 : SourceLedger502 bothOutputProblem525 where
  done := (· ∈ (frozenMixedTable521 true).released)
  backed := support (frozenMixedTableAttached521 true)
  table := frozenMixedTable521 true
  frames := []
  tableAttached := ⟨frozenMixedTableAttached521 true⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff (frozenMixedTableAttached521 true) e).symm
def bothOutputReader525 : G09OriginalReader522 bothOutputLedger525 :=
  readFromMixedFrameCatalogue524 bothOutputLedger525
    [⟨parentFrameWithChildOutput525,actual_parent_with_output_using_child_is_ready_at_its_original_source525⟩]

def childWithOutputFrame525 : AuthoredBodyFrame393 fullOutputCore525 actualChildOutReq525 :=
  ⟨0,actualChildOutDecl525,rfl,List.mem_cons_self,parentFrameWithChildOutput525.placement,fun _ => ⟨0,0,0⟩⟩
theorem childWithOutputChecked525 :
    DeclarationChecked (authoredRegistry fullOutputCore525.current).constructors
      (authoredRegistry fullOutputCore525.current).roles actualChildOutDecl525 := by
  have d : DeclarationReady (authoredRegistry fullOutputCore525.current) actualChildOutDecl525 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨d.signature,d.identified,d.produced,d.outputOnly,d.scopeOK,d.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)

def childWithOutputCand525 : AuthoredCandidate fullOutputCore525 actualChildOutReq525 actualChildOutDecl525 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    childWithOutputChecked525.signature,.ordered childWithOutputFrame525.input .nil⟩
def childWithOutputTape525 : CandidateTape fullOutputCore525 actualChildOutReq525
    (GeneralDeclarativeI65.visible fullOutputCore525 actualChildOutReq525) :=
  .next (.matched childWithOutputCand525) .nil
theorem noChildWithOutputRawCycle525 : ¬RootCycle bothOutputState525 actualChildOutReq525 := by
  intro loop
  exact Bool.noConfusion (show false = true from (check_raw_demand_cycle_exact496 ..).mpr loop)

def fullChildOutputOriginal525 : PhysicalOriginalFrame509 bothOutputProblem525 :=
  ⟨actualChildOutReq525,⟨childWithOutputFrame525,childWithOutputTape525,
    ⟨noChildWithOutputRawCycle525,rfl,rfl⟩,⟨childWithOutputCand525,0,0,.here _ _,rfl,rfl⟩,
    rfl,childWithOutputChecked525,by intro n h; cases h⟩⟩

def expectedFlow0Write525 : Check408.Write :=
  ⟨[710],1,0,⟨76,80⟩,.explicit parentReadsChildOutput525,.node 0 [444,89,89,89] []⟩
def expectedFlowWrites525 : List Check408.Write :=
  expectedFlow0Write525 :: expectedCompoundWrites525.drop 1 ++ [expectedChildOutWrite525]

def actualOutputFlow525 (children : List (PhysicalOriginalFrame509 bothOutputProblem525)) :
    Option Checker408.Result :=
  emitExplicitWithComputedWhere525 bothOutputReader525 (some (.allSafe [1])) children

theorem actual_where_child_and_parent_outputs_are_compiled_in_preorder_from_two_original_frames525 :
    (realizeCheckedSelectedFrame509 fullChildOutputOriginal525.2).isSome = false ∧
    (actualOutputFlow525 [fullChildOutputOriginal525]).map (fun r =>
      GeneralDeclarativeWitnessTree349.eqTree r.tree
        (GeneralDeclarativeWitnessTree349.dictionaryTree frozenMixedDictionary521) &&
      GeneralDeclarativeWitnessTree349.eqResult r.verdict (.selected frozenMixedDictionary521) &&
      WhereAssociated432.compareWrites432 r.writes expectedFlowWrites525) = some true ∧
    (actualOutputFlow525 []).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
