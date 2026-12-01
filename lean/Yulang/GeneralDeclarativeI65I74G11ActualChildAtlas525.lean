import Yulang.GeneralDeclarativeI65I74G11FrameAtlasCatalogue525
import Yulang.GeneralDeclarativeI65I74G11CompoundHeadFixture525

set_option maxHeartbeats 62000000
set_option maxRecDepth 57000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open WholeMerge517.Fixture
open GeneralDeclarations (Declaration DeclarationChecked Equation)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 SourceHead AuthoredCandidate CandidateTape)
open GeneralDictionaryAssociatedProvenance (Body)
open RetainedFull445 (FullProblem liftProblem)
open ResidualScope508
open OpenTail414 (check_raw_demand_cycle_exact496)

def actualChildOutputEq525 : Equation := ⟨209,88,.app 90 []⟩
def actualChildOutDecl525 : Declaration :=
  ⟨82,8,[],[],[actualChildOutputEq525],[]⟩

def actualChildOutBundle525 :=
  {frozenMixedBundle521 with
    roles := ⟨0,[⟨8,0,[(88,none)]⟩]⟩
    declarations := [actualChildOutDecl525]}

def actualChildOutEnv525 := (prepare actualChildOutBundle525).get (by decide +kernel)
def actualChildOutCore525 : GeneralDeclarativeI65.State :=
  ⟨⟨actualChildOutEnv525,⟨⟨[],[]⟩,[]⟩,[]⟩,List.replicate 90 [] ++ [[]],[],[]⟩
def actualChildOutState525 : I72.State := ⟨actualChildOutCore525,⟨fun _ _ _ _ => none⟩⟩
def actualChildOutReq525 : I72.Request := ⟨[710,0],⟨8,[],[⟨88,89⟩]⟩⟩
def actualChildOutProblem525 : FullProblem := liftProblem ⟨actualChildOutState525,actualChildOutReq525⟩

def actualChildOutFrame525 : AuthoredBodyFrame393 actualChildOutCore525 actualChildOutReq525 :=
  ⟨0,actualChildOutDecl525,rfl,by decide +kernel,compoundFrame525.placement,fun _ => ⟨0,0,0⟩⟩
theorem checkedChildOut525 :
    DeclarationChecked (authoredRegistry actualChildOutCore525.current).constructors
      (authoredRegistry actualChildOutCore525.current).roles actualChildOutDecl525 := by
  have declared : DeclarationReady (authoredRegistry actualChildOutCore525.current) actualChildOutDecl525 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨declared.signature,declared.identified,declared.produced,declared.outputOnly,declared.scopeOK,
    declared.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)

def actualChildOutHead525 : SourceHead actualChildOutCore525 actualChildOutReq525 actualChildOutDecl525 :=
  .ordered actualChildOutFrame525.input .nil
def actualChildOutCandidate525 : AuthoredCandidate actualChildOutCore525 actualChildOutReq525 actualChildOutDecl525 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    checkedChildOut525.signature,actualChildOutHead525⟩
def actualChildOutTape525 : CandidateTape actualChildOutCore525 actualChildOutReq525
    (GeneralDeclarativeI65.visible actualChildOutCore525 actualChildOutReq525) :=
  .next (.matched actualChildOutCandidate525) .nil
theorem actualChildOutRootSafe525 : ¬ RootCycle actualChildOutState525 actualChildOutReq525 := by
  intro loop
  exact Bool.noConfusion (show false = true from (check_raw_demand_cycle_exact496 ..).mpr loop)

def actualChildOutEntry525 : PhysicalOriginalFrame509 actualChildOutProblem525 :=
  ⟨actualChildOutReq525,⟨actualChildOutFrame525,actualChildOutTape525,
    ⟨actualChildOutRootSafe525,rfl,rfl⟩,⟨actualChildOutCandidate525,0,0,.here _ _,rfl,rfl⟩,
    rfl,checkedChildOut525,by intro n impossible; cases impossible⟩⟩

def expectedChildOutWrite525 : Check408.Write :=
  ⟨[710,0],0,0,⟨88,89⟩,.explicit actualChildOutputEq525,.node 4 [90] []⟩

theorem actual_original_child_catalogue_computes_its_typed_body_without_the_original_atlas525 :
    (realizeCheckedSelectedFrame509 actualChildOutEntry525.2).isSome = false ∧
    ((enrichedSourceChildTable525 [actualChildOutEntry525]).map fun table =>
      table.map fun row => WhereAssociated432.compareWrites432
        (Check408.encodedEventWrites row.2.1) [expectedChildOutWrite525]) = some [true] ∧
    ((sourceAtlasFromOriginalFrames525 [actualChildOutEntry525]).read
      {actualChildOutReq525 with occurrence := [710,1]} 0 ⟨0,by decide +kernel⟩
      (.explicit actualChildOutputEq525)).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
