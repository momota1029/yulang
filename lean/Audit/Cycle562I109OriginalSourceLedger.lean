import Yulang.GeneralDeclarativeI65I74OriginalSourceLedgerHandoff562
import Yulang.GeneralDeclarativeI65I74OriginalSourceLedgerAvailability562
import Yulang.GeneralDeclarativeI65I74SourceSupplyNativeCenterCounterexample503

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.OriginalStageAudit562
open NativeCenter503
open RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarativeI65 (B6OccurrenceAtlas401)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (restriction from_source)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralDeclarativeInlineTrace331 (Read)
open InputCoordinates475 (StampedRead rawAt FirstIs recoverOldStamps478)
open PreparedDeclarations463 (CertificateProtocol prepareTable readPrecheckedHead)
open CandidateTape485 (roster_cell_reads_exactly_its_two_original_slots485)
open G06Scope498

def nativeStage562 : OriginalFiniteSourceStage561 realProblem503 where
  authors := [⟨0,physicalString503,rfl⟩]
  outputs := []
  completionMarks := []
  ownerCoherent := by simp
  whereLocations := []
  authoredReads := []
  releasedReads := []

theorem old_ordinary_clash_still_exists_in_the_produced_stage562 :
    KnownClash502 (originalStageLedger562 nativeStage562) clashKey503 := by
  refine ⟨original503,head503,point503,.nominal 9 [],.nominal 9 [],[],
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel),
    rfl,rfl,rfl,rfl,.here,rfl,.here,?_ ,alias_refl _,rfl,by decide⟩
  apply from_source
  exact List.mem_cons_self

#guard !(readGuardedSourceClash507 (originalStageLedger562 nativeStage562) clashKey503 [])

theorem a_real_native_alternative_still_blocks_positive_ordinary_mismatch_after_production562 :
    KnownClash502 (originalStageLedger562 nativeStage562) clashKey503 ∧
    HasRigidMatch502 realProblem503 original503 ∧
    ∀ tok, readGuardedSourceClash507 (originalStageLedger562 nativeStage562) clashKey503 tok = false := by
  refine ⟨old_ordinary_clash_still_exists_in_the_produced_stage562,
    ⟨_,the_same_original_candidate_has_a_real_declared_native_head503⟩,?_⟩
  intro tok
  cases chk : readGuardedSourceClash507 (originalStageLedger562 nativeStage562) clashKey503 tok with
  | false => rfl
  | true =>
    obtain ⟨_,empty⟩ :=
      (checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 _ _ _).mp chk
    subst tok
    have no : readGuardedSourceClash507 (originalStageLedger562 nativeStage562) clashKey503 [] = false := by
      decide +kernel
    rw [no] at chk
    cases chk

def twinRow562 : Equation := ⟨0,.nominal 9 []⟩

def twinProblem562 : FullProblem :=
  let old := realProblem503.old.state.core
  let core : GeneralDeclarativeI65.State :=
    {old with current := {old.current with ordinary :=
      {old.current.ordinary with equations := [twinRow562,twinRow562]}}}
  let atlas : B6OccurrenceAtlas401 core := ⟨fun _ _ _ _ => none⟩
  liftProblem ⟨⟨core,atlas⟩,realProblem503.old.root⟩

def twinAuthors562 : List (AuthoredEquationEvent561 twinProblem562) :=
  [⟨1,twinRow562,rfl⟩,⟨0,twinRow562,rfl⟩]

def twinOffered562 : List StampedRead :=
  [⟨1,0,twinRow562⟩,⟨0,1,twinRow562⟩]

def twinCertificate562
    (authorBits : RecordTrail455.localAuthorBits twinProblem562.old.state.core.current.environment original503 = true) :
    CertificateProtocol twinProblem562.old.state.core.current where
  Data := Unit
  verify d _ := decide (d = original503)
  sound := by
    intro d _ yes
    obtain rfl : d = original503 := of_decide_eq_true yes
    obtain ⟨cover,sig,id,prod,only,scope⟩ :=
      (RecordTrail455.local_author_bits_exact455 ..).mp authorBits
    refine ⟨sig,id,prod,only,scope,GeneralDeclarativeWitnessModeDeclaration357.scoped_decl cover,?_⟩
    intro c h
    cases h

def twinDeclarations562 :=
  (prepareTable (twinCertificate562 (by decide +kernel)) [(original503,())]).get (by decide +kernel)

def twinHead562 :=
  (readPrecheckedHead (p := twinProblem562.old) twinDeclarations562 ⟨0,0⟩).get (by decide +kernel)

def twinAuthoredEvent562 : AuthoredInputEvent561 twinProblem562 twinAuthors562 where
  gd := twinDeclarations562
  head := twinHead562
  declarationOrdinal := 0
  original := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  offered := twinOffered562
  exactOffer := by
    intro point h
    simp only [twinOffered562,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ⟨⟨1,twinRow562,rfl⟩,rfl,rfl,rfl⟩
    · exact ⟨⟨0,twinRow562,rfl⟩,rfl,rfl,rfl⟩
  first := ⟨1,0,twinRow562⟩
  chosen := ⟨rfl,[],[⟨0,1,twinRow562⟩],rfl,by simp⟩
  uses := []
  read := by
    change Read ⟨(rawAt twinProblem562).normal,[twinRow562,twinRow562]⟩ .actual
      (.variable 0) (.nominal 9 []) []
    exact .expose (by intro _ h; cases h) (alias_refl _) List.mem_cons_self (.nominal .nil)

def twinStage562 : OriginalFiniteSourceStage561 twinProblem562 where
  authors := twinAuthors562
  outputs := []
  completionMarks := []
  ownerCoherent := by simp
  whereLocations := []
  authoredReads := [twinAuthoredEvent562]
  releasedReads := []

/-- A value-only recovery could accept both twin rows. A stage prior
retains the selected raw ordinal 1 at author ordinal 0, not the guessed 0. -/
theorem duplicate_equal_equations_keep_the_authored_first_physical_coordinate562 :
    ∃ prior : Producer479.PriorPhase,
      StagePrior561 twinStage562 (originalStageLedger562 twinStage562) prior ∧
      prior.recordedReads = some [⟨1,0⟩,⟨0,1⟩] ∧
      prior.recordedReads ≠ some [⟨0,0⟩,⟨1,1⟩] ∧
      recoverOldStamps478 (rawAt twinProblem562).equations prior.authors.authored
        [⟨1,0⟩,⟨0,1⟩] = some twinOffered562 := by
  obtain ⟨prior,kept,order,_,replay,_,_,_⟩ :=
    (original_stage_retains_each_independent_authored_or_released_event562 twinStage562).1
      twinAuthoredEvent562 List.mem_cons_self
  refine ⟨prior,kept,order,?_,replay⟩
  rw [order]
  decide

#guard (recoverOldStamps478 (rawAt twinProblem562).equations
  (originalStageTable562 twinStage562).authored [⟨0,0⟩,⟨1,1⟩]).isSome
#guard (originalStagePrior562 twinStage562 (some (InputReadPairs561 twinOffered562))).recordedReads ==
  some [⟨1,0⟩,⟨0,1⟩]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.OriginalStageAudit562

open Yulang.GeneralDeclarativeI65.I72.SourceSupport502
#print axioms fixed_original_source_ledger_producer_holds562
#print axioms original_stage_slots_and_origins_are_exact562
#print axioms original_stage_retains_each_independent_authored_or_released_event562
#print axioms authored_source_event_provides_the_exact_prior_for_the_same_typed_input562
#print axioms released_source_event_provides_the_exact_prior_for_the_same_typed_input562
#print axioms original_output_is_done_iff_the_same_original_issuer_has_a_mark562
#print axioms original_stage_backed_row_iff_actual_authored_or_completed_origin562
#print axioms a_pending_output_stays_in_the_original_raw_snapshot562
#print axioms OriginalStageAudit562.a_real_native_alternative_still_blocks_positive_ordinary_mismatch_after_production562
#print axioms OriginalStageAudit562.duplicate_equal_equations_keep_the_authored_first_physical_coordinate562
