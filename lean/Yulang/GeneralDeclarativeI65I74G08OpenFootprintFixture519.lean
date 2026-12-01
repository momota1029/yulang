import Yulang.GeneralDeclarativeI65I74G08OpenFootprint519
import Yulang.GeneralDeclarativeI65I74G08OpenArgumentFixture519

set_option maxHeartbeats 38000000
set_option maxRecDepth 49000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open RetainedFull445 (FullProblem liftProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessCoverageFixture357 (catalog prepare)
open GeneralSourceMetadataRows291 (Row)
open GeneralSourceMetadataBareBundle291 (InputBundle)

/-- This *separate* complete-geometry fixture adds a genuine old lower
payload definition. The C518 three-coordinate source is unchanged. -/
def openLowerDefinedCore519 : GeneralDeclarativeI65.State :=
  {literalPlainCore518 with current :=
    {literalPlainCore518.current with ordinary :=
      {literalPlainCore518.current.ordinary with equations :=
        wholeFixtureRows517 ++ [⟨30,.primitive .exactEmpty []⟩]}}}

def openLowerDefinedProblem519 : FullProblem :=
  liftProblem ⟨⟨openLowerDefinedCore519,⟨fun _ _ _ _ => none⟩⟩,literalPlainRequest518⟩

def openLowerDefinedChecked519 : CheckedTable openLowerDefinedCore519.current :=
  ⟨[literalPlainDecl518],fun _ inRows =>
    (List.mem_singleton.mp inRows).symm ▸ literal_plain_declaration_is_ready_in_source_scope_even_with_a_nullary_where518⟩

def openLowerDefinedPositions519 : Positions 4 :=
  ⟨#v[⟨.logical 10,0⟩,⟨.logical 30,4⟩,⟨.rowPos 0 [],0⟩,⟨.rowPos 4 [],4⟩],
    [.variant fixtureTag517,.exactEmpty],
    #v[singletonOriginalClass519 10,singletonOriginalClass519 30,
      singletonOriginalClass519 10,singletonOriginalClass519 30]⟩

def openLowerDefinedRel519 : List (Fin 4 × Fin 4) :=
  [(0,0),(0,2),(2,0),(2,2),(1,1),(1,3),(3,1),(3,3)]

def exactOpenTagKey519 : CandidateVisitKey485 4 := ⟨0,[(.tag fixtureTag517,[.variant])],[0,1]⟩

def onlyActualPlainTagVisit519 (ord : Nat) (key : CandidateVisitKey485 4) : Bool :=
  decide (ord = 0 ∧ key = exactOpenTagKey519)

def openLowerDefinedStart519 :=
  readOriginalOpenStart519 openLowerDefinedProblem519 openLowerDefinedChecked519 openLowerDefinedPositions519 0 0 0

def openLowerDefinedPalette519 :=
  computedOriginalPalette486 openLowerDefinedCore519 openLowerDefinedPositions519 openLowerDefinedRel519

def compiledOpenLowerTag519 := do
  let origin ← openLowerDefinedStart519
  compileScopedFootprint487 openLowerDefinedRel519 openLowerDefinedPalette519 0 origin.site
    (onlyActualPlainTagVisit519 0)

def checkedOpenLowerTagSigns519 := do
  let (keys,wires) ← compiledOpenLowerTag519
  readOpenFootprint519 openLowerDefinedProblem519 openLowerDefinedChecked519 openLowerDefinedPositions519
    openLowerDefinedRel519 0 onlyActualPlainTagVisit519 keys wires

theorem the_actual_merged_written_arms_are_not_independent_signed_visit_hops519 :
    (openLowerDefinedStart519.map fun start => (finiteExistingHops486 start.site).length) = some 0 ∧
    compiledOpenLowerTag519.map Prod.fst = some [] ∧ checkedOpenLowerTagSigns519 = some [] := by
  decide +kernel

def positiveStructuralHead519 : Declaration :=
  ⟨86,7,[.variant fixtureTag517 (.app 707 [])],[],[],[]⟩

def openStructuralCatalog519 : List Row :=
  catalog ++ [⟨707,some ⟨[],707⟩,.primitive .exactEmpty⟩]

def openStructuralBundle519 : InputBundle :=
  ⟨⟨.absent,openStructuralCatalog519⟩,⟨.absent,openStructuralCatalog519⟩,
    ⟨0,[⟨7,1,[]⟩]⟩,[positiveStructuralHead519]⟩

def openStructuralEnvironment519 := (prepare openStructuralBundle519).get (by decide +kernel)
def openStructuralCore519 : GeneralDeclarativeI65.State :=
  {openLowerDefinedCore519 with current := {openLowerDefinedCore519.current with environment := openStructuralEnvironment519}}
def openStructuralProblem519 : FullProblem :=
  liftProblem ⟨⟨openStructuralCore519,⟨fun _ _ _ _ => none⟩⟩,
    {literalPlainRequest518 with demand := {literalPlainRequest518.demand with outputs := []}}⟩

theorem open_structural_head_is_originally_ready519 :
    DeclarationReady (authoredRegistry openStructuralCore519.current) positiveStructuralHead519 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def openStructuralChecked519 : CheckedTable openStructuralCore519.current :=
  ⟨[positiveStructuralHead519],fun _ mem =>
    (List.mem_singleton.mp mem).symm ▸ open_structural_head_is_originally_ready519⟩

def openStructuralStart519 :=
  readOriginalOpenStart519 openStructuralProblem519 openStructuralChecked519 openLowerDefinedPositions519 0 0 0
def openStructuralPalette519 :=
  computedOriginalPalette486 openStructuralCore519 openLowerDefinedPositions519 openLowerDefinedRel519
def compiledOpenStructuralTag519 := do
  let origin ← openStructuralStart519
  compileScopedFootprint487 openLowerDefinedRel519 openStructuralPalette519 0 origin.site
    (onlyActualPlainTagVisit519 0)

def checkedOpenStructuralTag519 := do
  let (keys,wires) ← compiledOpenStructuralTag519
  readOpenFootprint519 openStructuralProblem519 openStructuralChecked519 openLowerDefinedPositions519
    openLowerDefinedRel519 0 onlyActualPlainTagVisit519 keys wires

theorem an_original_structural_open_head_has_one_signed_tag_hop_at_its_exact_lexical_edge519 :
    compiledOpenStructuralTag519.map Prod.fst = some [exactOpenTagKey519] ∧
    checkedOpenStructuralTag519 = some [false] := by decide +kernel

theorem required_real_tag_path_cannot_be_dropped_or_relocated_to_a_different_root519 :
    (do
      let (keys,wires) ← compiledOpenStructuralTag519
      pure ((readOpenFootprint519 openStructuralProblem519 openStructuralChecked519 openLowerDefinedPositions519
        openLowerDefinedRel519 0 onlyActualPlainTagVisit519 keys []).isSome,
        (readOpenFootprint519 openStructuralProblem519 openStructuralChecked519 openLowerDefinedPositions519
        openLowerDefinedRel519 1 onlyActualPlainTagVisit519 keys wires).isSome)) = some (false,false) := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
