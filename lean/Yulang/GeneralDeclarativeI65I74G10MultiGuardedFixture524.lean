import Yulang.GeneralDeclarativeI65I74G10GuardedReader524
import Yulang.GeneralDeclarativeI65I74G08ActualOuterRivalFixture520

set_option maxHeartbeats 43000000
set_option maxRecDepth 38000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open GeneralDeclarations (Declaration)
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517 WholeMerge517.Fixture

/-- The two authored misses need different positive tag clashes.
The third visible seat is neither a repeated import nor a second
arm of the winner. The off-role helper keeps raw ordinal 1 intact. -/
def extraGuardedRival524 : Declaration :=
  {outerRivalDecl520 with id := 182, head := [.variant (wrongOuterTag520+1) (.app 707 [])]}

def multiGuardedBundle524 : InputBundle :=
  {outerMixedBundle520 with declarations :=
    [literalNullaryChildDecl518,outerRivalDecl520,literalPlainDecl518,extraGuardedRival524]}
def multiGuardedEnv524 := (prepare multiGuardedBundle524).get (by decide +kernel)
def multiGuardedCore524 : GeneralDeclarativeI65.State :=
  {outerMixedCore520 with current := {outerMixedCore520.current with environment := multiGuardedEnv524}}
def multiGuardedProblem524 : FullProblem :=
  liftProblem ⟨⟨multiGuardedCore524,⟨fun _ _ _ _ => none⟩⟩,literalPlainRequest518⟩
def multiGuardedTable524 : Table := ⟨multiGuardedCore524.current.ordinary.equations,[],[]⟩
def multiGuardedAttached524 : Attached multiGuardedCore524.current.ordinary multiGuardedTable524 :=
  (attach _ _).get (by decide +kernel)
def multiGuardedLedger524 : SourceLedger502 multiGuardedProblem524 where
  done := (· ∈ multiGuardedTable524.released)
  backed := support multiGuardedAttached524
  table := multiGuardedTable524
  frames := []
  tableAttached := ⟨multiGuardedAttached524⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff multiGuardedAttached524 e).symm

theorem multi_guarded_winner_is_ready_at_new_actual_ordinal524 :
    DeclarationReady (authoredRegistry multiGuardedCore524.current) literalPlainDecl518 := by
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

theorem first_guarded_rival_is_ready524 :
    DeclarationReady (authoredRegistry multiGuardedCore524.current) outerRivalDecl520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
theorem second_guarded_rival_is_ready524 :
    DeclarationReady (authoredRegistry multiGuardedCore524.current) extraGuardedRival524 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
def multiGuardedChecked524 : CheckedTable multiGuardedCore524.current :=
  ⟨[outerRivalDecl520,literalPlainDecl518,extraGuardedRival524],fun _ member => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact first_guarded_rival_is_ready524
    · exact multi_guarded_winner_is_ready_at_new_actual_ordinal524
    · exact second_guarded_rival_is_ready524⟩

def multiGuardedFrame524 : AuthoredBodyFrame393 multiGuardedCore524 literalPlainRequest518 :=
  ⟨2,literalPlainDecl518,rfl,by decide +kernel,literalPlainFrame518.placement,literalPlainFrame518.input⟩

def multiGuardedRequests524 (hole : Option Nat := none) : SourceRequest524 multiGuardedLedger524 :=
  fun i raw d _ =>
    if hole = some i then none else if raw = 2 then
      (readPlainCandidateAtOriginalSlot518 (p := multiGuardedProblem524) _ raw d multiGuardedFrame524
        multi_guarded_winner_is_ready_at_new_actual_ordinal524
        [({actualLocalWholeReport517 with declaration := 2},localWholePhysicalWitness517)]).map
        (fun a => .inl (.originalMatch (.wholePlain a)))
    else some (.inr ())

def multiGuardedReader524 (hole : Option Nat := none) : G09OriginalReader522 multiGuardedLedger524 :=
  readRequestedGuarded524 (multiGuardedRequests524 hole)

def multiGuardedReceipt524 :=
  produceOpenSignedReceipt519 multiGuardedProblem524 multiGuardedChecked524 openLowerDefinedPositions519
    openLowerDefinedRel519 outerPermission520
def multiGuardedBits524 := do
  let (coords,receipt) ← multiGuardedReceipt524
  readOpenSignedRoster519 multiGuardedProblem524 multiGuardedChecked524 openLowerDefinedPositions519
    openLowerDefinedRel519 coords outerPermission520 receipt
def multiGuardedRun524 (hole : Option Nat := none) : Option Seat524 := do
  let (coords,receipt) ← multiGuardedReceipt524
  signedOriginalSeat524 (multiGuardedReader524 hole) multiGuardedChecked524 openLowerDefinedPositions519
    openLowerDefinedRel519 coords outerPermission520 receipt
def multiGuardedMarks524 : List MarkedSeat524 :=
  [⟨⟨0,1,86⟩,.incompatible⟩,⟨⟨1,2,81⟩,.matched⟩,⟨⟨2,3,182⟩,.incompatible⟩]

theorem two_original_guarded_conflicts_are_generated_without_any_claimed_conflict_receipt524 :
    (synthesizeReadyOuterRival520 multiGuardedLedger524 0 1 outerRivalDecl520).isSome = true ∧
    (synthesizeReadyOuterRival520 multiGuardedLedger524 2 3 extraGuardedRival524).isSome = true := by
  decide +kernel

theorem all_three_real_marks_and_signed_bits_reach_the_original_selected_head524 :
    checkOriginalMarks524 (multiGuardedReader524 none) multiGuardedMarks524 = true ∧
    multiGuardedBits524 = some [(1,false),(2,false),(3,false)] ∧
    multiGuardedRun524 none = some ⟨1,2,81⟩ := by
  decide +kernel

theorem omitting_either_real_guarded_rival_cannot_elect_even_with_the_same_real_signed_roster524 :
    multiGuardedBits524 = some [(1,false),(2,false),(3,false)] ∧
    multiGuardedRun524 (some 0) = none ∧ multiGuardedRun524 (some 2) = none := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
