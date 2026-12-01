import Yulang.GeneralDeclarativeI65I74G12SignedPlainSetup526

set_option maxHeartbeats 71000000
set_option maxRecDepth 63000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open WholeMerge517 WholeMerge517.Fixture
open OriginalElection524 OriginalElection524.Fixture
open GeneralDeclarations (DeclarationChecked)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 SourceHead AuthoredCandidate CandidateTape)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485
open ResidualScope508 (PhysicalOriginalFrame509)
open GeneralDeclarativeWitnessTree349 (eqTree eqResult)

def signedDefaultChildFrame526 : AuthoredBodyFrame393 signedDefaultCore526 literalPlainChild518 :=
  ⟨0,literalNullaryChildDecl518,rfl,List.mem_cons_self,signedDefaultFrame526.placement,signedDefaultFrame526.input⟩
theorem signed_default_child_is_the_actual_off_role_checked_declaration526 :
    DeclarationChecked (authoredRegistry signedDefaultCore526.current).constructors
      (authoredRegistry signedDefaultCore526.current).roles literalNullaryChildDecl518 := by
  have d : DeclarationReady (authoredRegistry signedDefaultCore526.current) literalNullaryChildDecl518 :=
    GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
      ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
  refine ⟨d.signature,d.identified,d.produced,d.outputOnly,d.scopeOK,d.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro cl h; cases h)
def signedDefaultChildCandidate526 : AuthoredCandidate signedDefaultCore526 literalPlainChild518 literalNullaryChildDecl518 :=
  ⟨List.mem_cons_self,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    signed_default_child_is_the_actual_off_role_checked_declaration526.signature,
    .ordered signedDefaultChildFrame526.input .nil⟩
def signedDefaultChildTape526 : CandidateTape signedDefaultCore526 literalPlainChild518
    (GeneralDeclarativeI65.visible signedDefaultCore526 literalPlainChild518) :=
  .next (.matched signedDefaultChildCandidate526) .nil
theorem signedDefaultChildSafe526 : ¬RootCycle signedDefaultState526 literalPlainChild518 := by
  intro loop
  exact Bool.noConfusion (show false = true from (OpenTail414.check_raw_demand_cycle_exact496 ..).mpr loop)
def signedDefaultChild526 : PhysicalOriginalFrame509 signedDefaultProblem526 :=
  ⟨literalPlainChild518,⟨signedDefaultChildFrame526,signedDefaultChildTape526,
    ⟨signedDefaultChildSafe526,rfl,rfl⟩,⟨signedDefaultChildCandidate526,0,0,.here _ _,rfl,rfl⟩,
    rfl,signed_default_child_is_the_actual_off_role_checked_declaration526,by intro n no; cases no⟩⟩

def actualSignedDefaultRun526
    (catalogue : List (PlainFrameInput524 signedDefaultProblem526))
    (children : List (PhysicalOriginalFrame509 signedDefaultProblem526)) : Option Checker408.Result := do
  let (coords,receipt) ← signedDefaultReceipt526
  emitSignedAuthoredWhere526 (signedDefaultReader526 catalogue) signedDefaultChecked526
    openLowerDefinedPositions519 openLowerDefinedRel519 coords outerPermission520 receipt children

def actualPlainSignedDefaultWrite526 : Check408.Write :=
  ⟨[710],2,0,⟨76,80⟩,.default 7 76 (.var 0),.node 0 [0,11,11,11] []⟩
def checkSignedDefaultResult526 (r : Checker408.Result) : Bool :=
  eqTree r.tree multiSourceReport524.tree && eqResult r.verdict multiSourceReport524.verdict &&
    WhereAssociated432.compareWrites432 r.writes [actualPlainSignedDefaultWrite526]

theorem a_genuine_signed_roster_elects_a_plain_default_and_its_real_where_child526 :
    (signedDefaultReceipt526.bind fun (coords,receipt) =>
      readOpenSignedRoster519 signedDefaultProblem526 signedDefaultChecked526
        openLowerDefinedPositions519 openLowerDefinedRel519 coords outerPermission520 receipt) =
          some [(1,false),(2,false),(3,false)] ∧
    (actualSignedDefaultRun526 [signedDefaultHeadCatalogue526] [signedDefaultChild526]).map checkSignedDefaultResult526 =
      some true ∧
    (actualSignedDefaultRun526 [] [signedDefaultChild526]).isSome = false ∧
    (actualSignedDefaultRun526 [signedDefaultHeadCatalogue526] []).isSome = false := by
  decide +kernel

theorem a_real_required_inner_signed_return_still_blocks_the_default_output_path526
    (read : G09OriginalReader522 nestedReturningLedger520)
    (frames : List (PhysicalOriginalFrame509 nestedReturningProblem520)) :
    (nestedReturningSignedReceipt520.map fun (coords,receipt) =>
      emitSignedAuthoredWhere526 read nestedReturningChecked520 nestedReturningGeometry520
        openLowerDefinedRel519 coords pairedInnerWirePermit520 receipt frames) = some none := by
  have h := (a_real_signed_nested_return_blocks_any_g10_source_read_even_with_a_real_center_clash524 read).1
  obtain ⟨⟨coords,receipt⟩,found,eq⟩ := Option.bind_eq_some_iff.mp h
  simp only [found,Option.map_some,emitSignedAuthoredWhere526]
  split
  · rfl
  · simp [eq,emitOriginalAuthoredWhere526,readSelectedOutputFrame526,electPreflightFirst524]

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
