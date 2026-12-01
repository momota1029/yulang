import Yulang.GeneralDeclarativeI65I74OriginalSourceLedgerReleaseRead562
import Yulang.GeneralDeclarativeI65I74SourceSupplyNativeCenterCounterexample503

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.PendingStageAudit562
open NativeCenter503 (fixedModes503 point503)
open RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredOutput393 B6OccurrenceAtlas401 originalOfWrite)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeWitnessNativeValue360 (Write)
open GeneralDeclarativeOrigins321 (restriction)
open CandidateTape485 (roster_cell_reads_exactly_its_two_original_slots485)
open NativeProducer465 (CheckedPhase PhaseOriginAt finite_phase_origin_check_iff_literal_placed_active_row)
open InputCoordinates475 (rawAt)

def outputBody562 : GeneralDeclarations.Equation := ⟨70,8,.app 9 []⟩

def outputDecl562 : Declaration := ⟨81,7,[.app 9 []],[],[outputBody562],[]⟩

def outputBundle562 : InputBundle :=
  let constructors : List Row := [⟨9,some ⟨[],9⟩,.invariant⟩]
  ⟨⟨.absent,constructors⟩,⟨.absent,constructors⟩,⟨0,[⟨7,1,[⟨8,none⟩]⟩]⟩,[outputDecl562]⟩

def origOutputRow562 : Equation := ⟨4,.nominal 9 []⟩
def origOutputWrite562 : Write := ⟨⟨⟨[61,0],7,81,3⟩,0,0,8,4,0⟩,.nullary 9⟩

def makeOutputProblem562 : Option Checker408.Problem := do
  let graph ← compile fixedModes503
  let source ← GeneralSourceMetadataBareBundle291.compile outputBundle562
  let env : Environment := ⟨0,0,0,fixedModes503,graph,source⟩
  let s : GeneralDeclarativeI65.State :=
    ⟨⟨env,⟨⟨[],[]⟩,[origOutputRow562]⟩,[]⟩,
      List.replicate 10 [],[originalOfWrite origOutputWrite562],[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[61,0],⟨7,[point503],[⟨8,4⟩]⟩⟩⟩

def outputProblem562 : FullProblem := liftProblem (makeOutputProblem562.get (by decide +kernel))

def outputFrame562 : AuthoredBodyFrame393 outputProblem562.old.state.core outputProblem562.old.root :=
  ⟨0,outputDecl562,rfl,by decide +kernel,⟨fun _ _ => point503,fun _ _ => 0⟩,fun _ => point503⟩

def actualOrdinaryWrite562 : AuthoredOutput393 outputFrame562 ⟨0,by decide +kernel⟩ where
  body := .explicit outputBody562
  supplied := .explicit outputBody562 List.mem_cons_self rfl
  write := .ordinary origOutputRow562
  builds := by
    refine .ordinary (nf := .nominal 9 []) ?_ ?_
    · change ∀ n : Nat, n ∈ ([] : List Nat) → _
      simp
    · rfl

def originalPendingOutput562 : OutputEquationEvent561 outputProblem562 where
  rawOrdinal := 0
  row := origOutputRow562
  atRaw := rfl
  owner := 77
  issuer := outputProblem562.old.root
  frame := outputFrame562
  index := 0
  original := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  output := ⟨0,by decide +kernel⟩
  placement := .ordinary actualOrdinaryWrite562 rfl

def nativePendingOutput562 : OutputEquationEvent561 outputProblem562 :=
  let o := originalPendingOutput562
  ⟨o.rawOrdinal,o.row,o.atRaw,o.owner,o.issuer,o.frame,o.index,o.original,o.output,
    OutputPlacement561.native (frame := outputFrame562) origOutputWrite562 0
      rfl rfl rfl rfl rfl rfl rfl .direct⟩

def pendingOutputStage562 : OriginalFiniteSourceStage561 outputProblem562 where
  authors := []
  outputs := [nativePendingOutput562]
  completionMarks := []
  ownerCoherent := by
    intro a aAt b bAt _
    obtain rfl := List.mem_singleton.mp aAt
    obtain rfl := List.mem_singleton.mp bAt
    exact ⟨rfl,rfl⟩
  whereLocations := []
  authoredReads := []
  releasedReads := []

def independentlyAuthoredAlso562 : OriginalFiniteSourceStage561 outputProblem562 where
  authors := [⟨0,origOutputRow562,rfl⟩]
  outputs := [originalPendingOutput562]
  completionMarks := []
  ownerCoherent := by
    intro a aAt b bAt _
    obtain rfl := List.mem_singleton.mp aAt
    obtain rfl := List.mem_singleton.mp bAt
    exact ⟨rfl,rfl⟩
  whereLocations := []
  authoredReads := []
  releasedReads := []

theorem the_real_pending_emission_is_stored_but_not_usable_without_its_own_origin562 :
    (rawAt outputProblem562).equations[0]? = some origOutputRow562 ∧
    (originalStageTable562 pendingOutputStage562).produced = [(origOutputRow562,77)] ∧
    ¬ (originalStageLedger562 pendingOutputStage562).done 77 ∧
    origOutputRow562 ∉ (restriction (originalStageLedger562 pendingOutputStage562).backed).equations ∧
    origOutputRow562 ∈ (restriction (originalStageLedger562 independentlyAuthoredAlso562).backed).equations := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact (a_pending_output_stays_in_the_original_raw_snapshot562
      pendingOutputStage562 nativePendingOutput562 List.mem_cons_self (by intro mark notThere _; exact List.not_mem_nil notThere)).2
  · intro available
    have auth := (original_stage_backed_row_iff_actual_authored_or_completed_origin562 _ _).mp available
    simp [pendingOutputStage562] at auth
    obtain ⟨_,_,notThere,_⟩ := auth
    exact List.not_mem_nil notThere
  · exact (original_stage_backed_row_iff_actual_authored_or_completed_origin562 _ _).mpr
      (.inl ⟨⟨0,origOutputRow562,rfl⟩,List.mem_cons_self,rfl⟩)

def independentlyGranted562 : CheckedPhase outputProblem562.old.state.core :=
  ⟨⟨rawAt outputProblem562,⟨[origOutputWrite562.address.owner],[origOutputWrite562]⟩⟩,
    rfl,⟨[origOutputWrite562.address]⟩⟩

theorem a_live_exact_native_grant_cannot_invent_a_missing_original_completion562 :
    PhaseOriginAt independentlyGranted562 origOutputWrite562 origOutputRow562.left 0 ∧
      ¬ Nonempty (ReleasedInputEvent561 outputProblem562 pendingOutputStage562.outputs
        pendingOutputStage562.completionMarks) := by
  refine ⟨(finite_phase_origin_check_iff_literal_placed_active_row ..).mp (by decide +kernel),?_⟩
  rintro ⟨released⟩
  obtain ⟨event,atMark,_⟩ := released.grantedIssuer
  exact List.not_mem_nil atMark

#guard !(readOriginalStageRelease562 pendingOutputStage562 ⟨0,by decide +kernel⟩
  independentlyGranted562 origOutputWrite562 0).isSome

theorem the_finite_reader_refuses_the_actual_grant_without_the_earlier_issuer_mark562 :
    readOriginalStageRelease562 pendingOutputStage562 ⟨0,by decide +kernel⟩
      independentlyGranted562 origOutputWrite562 0 = none :=
  missing_same_issuer_completion_blocks_the_stage_release_reader562 pendingOutputStage562
    ⟨0,by decide +kernel⟩ independentlyGranted562 origOutputWrite562 0 (by
    intro mark absent _
    exact List.not_mem_nil absent)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.PendingStageAudit562

open Yulang.GeneralDeclarativeI65.I72.SourceSupport502.PendingStageAudit562
#print axioms the_real_pending_emission_is_stored_but_not_usable_without_its_own_origin562
#print axioms a_live_exact_native_grant_cannot_invent_a_missing_original_completion562

open Yulang.GeneralDeclarativeI65.I72.SourceSupport502
#print axioms exact_original_release_event_is_read_at_its_own_stage_coordinates562
#print axioms a_stage_release_read_retains_all_supplied_physical_coordinates562
#print axioms the_finite_reader_refuses_the_actual_grant_without_the_earlier_issuer_mark562
#print axioms stage_release_is_some_iff_original_placement_completion_and_current_grant562
