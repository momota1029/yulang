import Yulang.GeneralDeclarativeI65I74G08GuardedOriginalRoster520
import Yulang.GeneralDeclarativeI65I74G08ActualMixedOpenRoster519
import Yulang.GeneralDeclarativeI65I74G08OpenSignedBodyFixture519
import Yulang.GeneralDeclarativeI65I74G07ReadNativeRival510

set_option maxHeartbeats 55000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open GeneralDeclarations (Declaration)
open RetainedFull445 (FullProblem liftProblem)
open PreparedDeclarations463 (CheckedTable)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 B6MixedRhs401)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeOrigins321 (Supported backed_iff)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open CandidateTape485
open G06Scope498 (G06ConflictKey498)
open ResidualScope508 (requestEq509)
open SourceSupport502 (SourceLedger502 readGuardedSourceClash507)

def wrongOuterTag520 := fixtureTag517 + 1

/-- The actual alternative declaration has a different authored outer
tag, with a genuine structural child, rather than a native head or a
second arm of the winner. The unrelated first raw declaration is retained. -/
def outerRivalDecl520 : Declaration :=
  {mixedLegacyDecl519 with head := [.variant wrongOuterTag520 (.app 707 [])]}

def outerMixedBundle520 : InputBundle :=
  {mixedOpenBundle519 with declarations := [literalNullaryChildDecl518,literalPlainDecl518,outerRivalDecl520]}

def outerMixedEnvironment520 := (prepare outerMixedBundle520).get (by decide +kernel)

def outerMixedCore520 : GeneralDeclarativeI65.State :=
  {openLowerDefinedCore519 with current := {openLowerDefinedCore519.current with environment := outerMixedEnvironment520}}

def outerMixedB6Plan520 : B6MixedRhs401 outerMixedCore520 false
    (normalize (bodyPattern literalPlainBody518)) := .binder 101 ()

def outerMixedAtlas520 : B6OccurrenceAtlas401 outerMixedCore520 :=
  ⟨fun q ord i body =>
    letI := requestEq509
    if q = literalPlainRequest518 ∧ ord = 1 ∧ i.val = 0 then
      if h : literalPlainBody518 = body then some (h ▸ outerMixedB6Plan520) else none
    else none⟩

def outerMixedState520 : I72.State := ⟨outerMixedCore520,outerMixedAtlas520⟩
def outerMixedProblem520 : FullProblem := liftProblem ⟨outerMixedState520,literalPlainRequest518⟩

def outerMixedBacking520 : Supported outerMixedCore520.current.ordinary (fun _ => False) where
  derivesFrom e
    | .source => e ∈ signedOpenRows519
    | .output _ => False
  ordinary := by
    intro e origin h
    cases origin with
    | source => exact h
    | output _ => exact False.elim h

def outerMixedLedger520 : SourceLedger502 outerMixedProblem520 where
  done := fun _ => False
  backed := outerMixedBacking520
  table := ⟨signedOpenRows519,[],[]⟩
  frames := []
  tableAttached := ⟨⟨fun _ h => h,fun _ h => False.elim (List.not_mem_nil h)⟩⟩
  released := by intro _ h; cases h
  visible := by
    intro e
    change e ∈ signedOpenRows519 ↔
      e ∈ (GeneralDeclarativeOrigins321.restriction outerMixedBacking520).equations
    rw [backed_iff outerMixedBacking520 e]
    exact ⟨fun h => ⟨.source,h,.source⟩,fun ⟨_,h,k⟩ => by
      cases k with
      | source => exact h
      | completed bad => exact False.elim bad⟩

theorem outer_mixed_plain_ready_at_its_actual_raw_slot520 :
    DeclarationReady (authoredRegistry outerMixedCore520.current) literalPlainDecl518 := by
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

theorem outer_mixed_rival_is_a_real_checked_declaration520 :
    DeclarationReady (authoredRegistry outerMixedCore520.current) outerRivalDecl520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def outerMixedChecked520 : CheckedTable outerMixedCore520.current :=
  ⟨[literalPlainDecl518,outerRivalDecl520],fun d member => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact outer_mixed_plain_ready_at_its_actual_raw_slot520
    · exact outer_mixed_rival_is_a_real_checked_declaration520⟩

def outerMixedFrame520 : AuthoredBodyFrame393 outerMixedCore520 literalPlainRequest518 :=
  ⟨1,literalPlainDecl518,rfl,by decide +kernel,literalPlainFrame518.placement,literalPlainFrame518.input⟩

def exactOuterKey520 : G06ConflictKey498 :=
  ⟨1,2,0,(10,11,12),11,PlainMerged416.variantRow416 11 fixtureTag517 31,
    .variant wrongOuterTag520,.variant fixtureTag517⟩

def exactOuterWire520 : GuardedOuterWire520 := ⟨exactOuterKey520,1,[]⟩

def outerMixedCandidatePacket520 (w : Option GuardedOuterWire520) :
    OriginalAssessmentInput520 outerMixedProblem520 (PlainSourceRows518 outerMixedLedger520) :=
  fun _ ord d _ =>
    if ord = 1 then
      (readPlainCandidateAtOriginalSlot518 (p:=outerMixedProblem520) _ ord d outerMixedFrame520
        outer_mixed_plain_ready_at_its_actual_raw_slot520 mixedPlainReports519).map
          (fun actual => .inl (.matched (.wholePlain actual)))
    else if ord = 2 then w.map Sum.inr else none

def actualOuterMixedTape520 (w : Option GuardedOuterWire520 := some exactOuterWire520) :=
  readGuardedG08Roster520 (readGuardedAssessment520 outerMixedLedger520 (outerMixedCandidatePacket520 w))
    0 (visible485 outerMixedProblem520)

def outerPermission520 : Nat → CandidateVisitKey485 4 → Bool := fun _ _ => false

def actualOuterMixedReceipt520 :=
  produceOpenSignedReceipt519 outerMixedProblem520 outerMixedChecked520 openLowerDefinedPositions519
    openLowerDefinedRel519 outerPermission520

def selectedOuterMixed520 (w : Option GuardedOuterWire520 := some exactOuterWire520) := do
  let t ← actualOuterMixedTape520 w
  let (coords,receipt) ← actualOuterMixedReceipt520
  electGuardedOpenRoster520 t outerMixedChecked520 openLowerDefinedPositions519
    openLowerDefinedRel519 coords outerPermission520 receipt

theorem original_nonpoint_rival_reads_a_guarded_independent_center_clash520 :
    readGuardedSourceClash507 outerMixedLedger520 exactOuterKey520 [] = true ∧
    (readGuardedOuterRival520 outerMixedLedger520 1 2 outerRivalDecl520 exactOuterWire520).isSome = true ∧
    (ResidualScope508.readNativeRival510 outerMixedCore520 literalPlainRequest518 outerRivalDecl520).isSome = false := by
  decide +kernel

theorem actual_mixed_source_passes_every_original_signed_cell_then_has_one_whole_plain_winner520 :
    (actualOuterMixedReceipt520.bind fun (coords,receipt) =>
      readOpenSignedRoster519 outerMixedProblem520 outerMixedChecked520 openLowerDefinedPositions519
        openLowerDefinedRel519 coords outerPermission520 receipt) = some [(1,false),(2,false)] ∧
    (selectedOuterMixed520 (some exactOuterWire520)).map (fun c => (c.visible,c.raw,c.decl.id)) =
      some (0,1,81) := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
