import Yulang.GeneralDeclarativeI65I74G08ComputeOpenReceipt519
import Yulang.GeneralDeclarativeI65I74G08OpenFootprintFixture519

set_option maxHeartbeats 45000000
set_option maxRecDepth 52000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open RetainedFull445 (FullProblem liftProblem)
open PreparedDeclarations463 (CheckedTable)
open CandidateTape485
open ObservationRawAlias471 (ClassWire)
open ObservationAlternatives473 (Positions)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredCandidate)
open GeneralDeclarativeHead320 (Equation)

/-- The leading raw declaration is for a different role, so visible positions
0,1 must map to physical declarations 1,2. A proof of the second candidate
uses the genuine nested exact-empty source pattern, not a shape guessed by
the signed validator. -/
def mixedLegacyDecl519 : Declaration :=
  {positiveStructuralHead519 with associated := [⟨206,76,.app 707 []⟩]}

def mixedOpenBundle519 : InputBundle :=
  ⟨⟨.absent,openStructuralCatalog519⟩,⟨.absent,openStructuralCatalog519⟩,
    ⟨0,[⟨7,1,[(76,none)]⟩,⟨8,0,[]⟩]⟩,[literalNullaryChildDecl518,literalPlainDecl518,mixedLegacyDecl519]⟩

def mixedOpenEnvironment519 := (prepare mixedOpenBundle519).get (by decide +kernel)

def mixedLegacyCenterRow519 : Equation := ⟨11,.variant fixtureTag517 (.primitive .exactEmpty [])⟩

def mixedOpenRows519 : List Equation :=
  wholeFixtureRows517 ++ [⟨30,.primitive .exactEmpty []⟩,mixedLegacyCenterRow519]

def mixedOpenCore519 : GeneralDeclarativeI65.State :=
  {openLowerDefinedCore519 with current :=
    {openLowerDefinedCore519.current with
      environment := mixedOpenEnvironment519,
      ordinary := ⟨⟨[],[(10,11),(11,12)]⟩,mixedOpenRows519⟩}}

def mixedOpenProblem519 : FullProblem :=
  liftProblem ⟨⟨mixedOpenCore519,⟨fun _ _ _ _ => none⟩⟩,literalPlainRequest518⟩

theorem mixed_open_plain_declaration_is_ready_at_its_real_source519 :
    DeclarationReady (authoredRegistry mixedOpenCore519.current) literalPlainDecl518 := by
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

theorem mixed_open_legacy_declaration_is_ready_at_its_real_source519 :
    DeclarationReady (authoredRegistry mixedOpenCore519.current) mixedLegacyDecl519 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def mixedOpenChecked519 : CheckedTable mixedOpenCore519.current :=
  ⟨[literalPlainDecl518,mixedLegacyDecl519],fun d mem => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact mixed_open_plain_declaration_is_ready_at_its_real_source519
    · exact mixed_open_legacy_declaration_is_ready_at_its_real_source519⟩

def mixedPlainFrame519 : AuthoredBodyFrame393 mixedOpenCore519 literalPlainRequest518 :=
  ⟨1,literalPlainDecl518,rfl,by decide +kernel,literalPlainFrame518.placement,literalPlainFrame518.input⟩

theorem the_other_actual_legacy_head_reads_its_literal_exact_empty_payload519 :
    GeneralDeclarativeI65.DeepHead mixedOpenCore519 (fun _ => ⟨0,0,0⟩) ⟨10,11,12⟩
      (.variant fixtureTag517 (.app 707 [])) := by
  refine .ordinary ⟨⟨.interval (by simp [mixedOpenCore519]),.interval (by simp [mixedOpenCore519])⟩,
    .variant fixtureTag517 (.primitive .exactEmpty []),rfl,.direct (.whole ?_)⟩
  change mixedLegacyCenterRow519 ∈ mixedOpenRows519
  simp [mixedOpenRows519]

def mixedLegacyActualCandidate519 : AuthoredCandidate mixedOpenCore519 literalPlainRequest518 mixedLegacyDecl519 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    mixed_open_legacy_declaration_is_ready_at_its_real_source519.signature,
    .ordered _ (.cons the_other_actual_legacy_head_reads_its_literal_exact_empty_payload519 .nil)⟩

def mixedPlainReports519 : List PlainArgumentPacket518 :=
  [({actualLocalWholeReport517 with declaration := 1},localWholePhysicalWitness517)]

def mixedActualOpenReader519 (dontReadLegacy : Bool) :
    OriginalCandidateReader518 mixedOpenProblem519 mixedOpenRows519 :=
  fun _ ord d _ =>
    if ord = 1 then
      (readPlainCandidateAtOriginalSlot518 (p:=mixedOpenProblem519) mixedOpenRows519 ord d mixedPlainFrame519
        mixed_open_plain_declaration_is_ready_at_its_real_source519 mixedPlainReports519).map
          (fun actual => .matched (.wholePlain actual))
    else if dontReadLegacy then none
    else if exact : mixedLegacyDecl519 = d then
      some (.matched (.legacy (exact ▸ mixedLegacyActualCandidate519)))
    else none

def mixedActualOpenTape519 (omitLegacy : Bool := false) :=
  readActualG08Roster518 (mixedActualOpenReader519 omitLegacy) 0 (visible485 mixedOpenProblem519)

def mixedFirstClass519 : ClassWire :=
  ⟨[(10,.same)],⟨(List.range 90).map (fun j =>
    if j = 10 then 1 else if j = 11 ∨ j = 12 then 2 else 0),[0,1,0]⟩⟩

def mixedOpenPositions519 : Positions 4 :=
  {openLowerDefinedPositions519 with classes := #v[mixedFirstClass519,singletonOriginalClass519 30,
    mixedFirstClass519,singletonOriginalClass519 30]}

def mixedOpenPermission519 (raw : Nat) (k : CandidateVisitKey485 4) : Bool :=
  decide (raw = 2 ∧ k = exactOpenTagKey519)

def mixedOpenReceipt519 :=
  produceOpenSignedReceipt519 mixedOpenProblem519 mixedOpenChecked519 mixedOpenPositions519
    openLowerDefinedRel519 mixedOpenPermission519

theorem mixed_open_source_produces_two_candidates_at_distinct_actual_addresses519 :
    (mixedActualOpenTape519 false).map (fun t => t.positiveCells.map (fun c => (c.visible,c.raw,c.decl.id))) =
      some [(0,1,81),(1,2,86)] ∧
    (mixedActualOpenTape519 true).isSome = false := by decide +kernel

theorem the_computed_mixed_open_receipt_keeps_the_real_joined_root_and_nonempty_legacy_visit519 :
    (mixedOpenReceipt519.map (fun x => (x.1.map Fin.val,
      x.2.authoredTape.map (fun entry => (entry.1,entry.2.visibleOrdinal,
        entry.2.paths.map candidateVisitKey485))))) =
      some ([0],[(1,0,[]),(2,1,[exactOpenTagKey519])]) := by decide +kernel

theorem a_typed_mixed_open_root_replays_every_sign_but_never_picks_one_of_two_genuine_matches519 :
    (mixedOpenReceipt519.bind (fun r =>
      readOpenSignedRoster519 mixedOpenProblem519 mixedOpenChecked519 mixedOpenPositions519
        openLowerDefinedRel519 r.1 mixedOpenPermission519 r.2)) = some [(1,false),(2,false)] ∧
    (do
      let tape ← mixedActualOpenTape519 false
      let (coords,receipt) ← mixedOpenReceipt519
      pure (selectWithOpenSignedRoster519 tape mixedOpenChecked519 mixedOpenPositions519
        openLowerDefinedRel519 coords mixedOpenPermission519 receipt).isSome) = some false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
