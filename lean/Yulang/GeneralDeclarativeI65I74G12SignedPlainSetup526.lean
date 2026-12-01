import Yulang.GeneralDeclarativeI65I74G12SignedPriority526
import Yulang.GeneralDeclarativeI65I74G10FullAutomaticFixture524

set_option maxHeartbeats 71000000
set_option maxRecDepth 63000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open WholeMerge517 WholeMerge517.Fixture
open OriginalElection524 OriginalElection524.Fixture
open MergedAmbiguity522 (G09OriginalReader522)
open GeneralDeclarations (Declaration DeclarationChecked)
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open PreparedDeclarations463 (CheckedTable)
open CandidateTape485

def signedDefaultWinner526 : Declaration := {literalPlainDecl518 with associated := []}
def signedDefaultBundle526 :=
  {multiGuardedBundle524 with
    roles := ⟨0,[⟨7,1,[(76,some (.var 0))]⟩,⟨8,0,[]⟩]⟩
    declarations := [literalNullaryChildDecl518,outerRivalDecl520,signedDefaultWinner526,extraGuardedRival524]}
def signedDefaultEnv526 := (prepare signedDefaultBundle526).get (by decide +kernel)
def signedDefaultCore526 : GeneralDeclarativeI65.State :=
  {multiGuardedCore524 with current := {multiGuardedCore524.current with environment := signedDefaultEnv526}}
def signedDefaultState526 : I72.State := ⟨signedDefaultCore526,⟨fun _ _ _ _ => none⟩⟩
def signedDefaultProblem526 : FullProblem := liftProblem ⟨signedDefaultState526,literalPlainRequest518⟩

def signedDefaultTable526 : Table := ⟨signedDefaultCore526.current.ordinary.equations,[],[]⟩
def signedDefaultAttached526 : Attached signedDefaultCore526.current.ordinary signedDefaultTable526 :=
  (attach _ _).get (by decide +kernel)
def signedDefaultLedger526 : SourceLedger502 signedDefaultProblem526 where
  done := (· ∈ signedDefaultTable526.released)
  backed := support signedDefaultAttached526
  table := signedDefaultTable526
  frames := []
  tableAttached := ⟨signedDefaultAttached526⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff signedDefaultAttached526 e).symm

theorem the_signed_default_winner_is_ready_at_its_original_plain_head526 :
    DeclarationReady (authoredRegistry signedDefaultCore526.current) signedDefaultWinner526 := by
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
theorem first_actual_signed_default_rival_ready526 :
    DeclarationReady (authoredRegistry signedDefaultCore526.current) outerRivalDecl520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
theorem last_actual_signed_default_rival_ready526 :
    DeclarationReady (authoredRegistry signedDefaultCore526.current) extraGuardedRival524 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
def signedDefaultChecked526 : CheckedTable signedDefaultCore526.current :=
  ⟨[outerRivalDecl520,signedDefaultWinner526,extraGuardedRival524],fun _ member => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact first_actual_signed_default_rival_ready526
    · exact the_signed_default_winner_is_ready_at_its_original_plain_head526
    · exact last_actual_signed_default_rival_ready526⟩

def signedDefaultFrame526 : AuthoredBodyFrame393 signedDefaultCore526 literalPlainRequest518 :=
  ⟨2,signedDefaultWinner526,rfl,by decide +kernel,literalPlainFrame518.placement,literalPlainFrame518.input⟩
def signedDefaultHeadCatalogue526 : PlainFrameInput524 signedDefaultProblem526 :=
  ⟨signedDefaultFrame526,the_signed_default_winner_is_ready_at_its_original_plain_head526⟩
def signedDefaultReader526 (frames : List (PlainFrameInput524 signedDefaultProblem526)) :
    G09OriginalReader522 signedDefaultLedger526 :=
  automaticPlainOrGuarded524 signedDefaultLedger526 frames (fun _ _ _ _ => none)
def signedDefaultReceipt526 :=
  produceOpenSignedReceipt519 signedDefaultProblem526 signedDefaultChecked526
    openLowerDefinedPositions519 openLowerDefinedRel519 outerPermission520

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
