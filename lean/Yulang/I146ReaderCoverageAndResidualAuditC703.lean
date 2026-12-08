import Yulang.I146FixedCallbackActualHandoffC703
import Yulang.I145InternalReceiptC696

/-! Audit the inherited source controls separately from a final
fragment theorem. In particular, a typed residual that the current
reader misses is not evidence for a rejection. -/
namespace Yulang.I146.C703.FixedReader

open Core.PresenceGeneration (Comp)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144
open C690.Fragment (Program)
open C690.Interface (Residual Outcome Typed)
open C690.Controls (both echo one strip strip2 field branchPair)
open Yulang.I145.C696.Controls (polyId recordChoice badCallee)
open Yulang.I145.C696.Structural (CandidateF InternalReceipt resumeInternal any_deferred_compiles_internal)
open Yulang.I146.C698.Shared (Readback)
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C700.Certified (advance prepare dataLayer)
open Yulang.I146.C700.Conformance (GroundExact)
open Yulang.I146.C700.Profile (sourceProfile dataFirst actual_data_first_total_exact)
open Yulang.I146.C703.ProgramReader (Published)
open Yulang.I146.C701.Boundary (outwardCapture result source_outward_capture_is_typed)

theorem ground_scalar_examples_use_the_same_extended_checker
    (i : Input s) (old : GroundExact i) : Exact (Program.ground (n := 1) i) :=
  previous_certified_models_keep_the_identical_published_readback _
    (MaskedReader.no_previously_proved_checked_results_are_lost _
      (ProgramReader.ground_models_are_preserved i old))

theorem explicit_ground_poly_identity_keeps_its_actual_checked_models :
    Exact (Program.ground (n := 1) polyId) := by
  obtain ⟨r,old,all⟩ := Yulang.I146.C699.Local.ClosedHigher.actual_polymorphic_id_exact
  have now := Yulang.I146.C700.Wide.keeps_previous_view _ _
    (Yulang.I146.C700.ProductCapture.keeps_previous_display _ _
      (Yulang.I146.C700.BoolLedger.constrained_keeps_existing _ _ old))
  have no : sourceProfile polyId = false := rfl
  exact ground_scalar_examples_use_the_same_extended_checker _ ⟨r,by
    simp [dataFirst,Yulang.I146.C700.Profile.dataReadback,no,now],all⟩

theorem all_inherited_positive_ground_controls_have_a_real_readback :
    Exact (Program.ground (n := 1) both) ∧
    Exact (Program.ground (n := 1) echo) ∧
    Exact (Program.ground (n := 1) one) ∧
    Exact (Program.ground (n := 1) strip) ∧
    Exact (Program.ground (n := 1) strip2) ∧
    Exact (Program.ground (n := 1) polyId) ∧
    Exact (Program.ground (n := 1) recordChoice) ∧
    Exact (Program.ground (n := 1) field) ∧
    Exact (Program.ground (n := 1) branchPair) := by
  obtain ⟨b,e,s,t,_,_,_,_⟩ := Yulang.I146.C700.Conformance.eight_examples_currently_through_common_check
  exact ⟨ground_scalar_examples_use_the_same_extended_checker _ b,
    ground_scalar_examples_use_the_same_extended_checker _ e,
    ground_scalar_examples_use_the_same_extended_checker _ (actual_data_first_total_exact one rfl),
    ground_scalar_examples_use_the_same_extended_checker _ s,
    ground_scalar_examples_use_the_same_extended_checker _ t,
    explicit_ground_poly_identity_keeps_its_actual_checked_models,
    ground_scalar_examples_use_the_same_extended_checker _ (actual_data_first_total_exact recordChoice rfl),
    ground_scalar_examples_use_the_same_extended_checker _ (actual_data_first_total_exact field rfl),
    ground_scalar_examples_use_the_same_extended_checker _ (actual_data_first_total_exact branchPair rfl)⟩

theorem every_legacy_positive_control_and_the_annotated_callback_uses_one_reader :
    Exact (Program.ground (n := 1) both) ∧
    Exact (Program.ground (n := 1) echo) ∧
    Exact (Program.ground (n := 1) one) ∧
    Exact (Program.ground (n := 1) strip) ∧
    Exact (Program.ground (n := 1) strip2) ∧
    Exact (Program.ground (n := 1) polyId) ∧
    Exact (Program.ground (n := 1) recordChoice) ∧
    Exact (Program.ground (n := 1) field) ∧
    Exact (Program.ground (n := 1) branchPair) ∧
    Exact (Program.family (s := 1) C690.Controls.send) ∧
    Exact (Program.family (s := 1) C693.Structural.RecordGap.raw) ∧
    Exact (Program.family (s := 1) C692.PolyControls.escapingInput) ∧
    Exact (Program.family (s := 1) Yulang.I146.C698.Shared.Assembly.explicitStop) := by
  obtain ⟨b,e,o,s,t,p,r,f,k⟩ := all_inherited_positive_ground_controls_have_a_real_readback
  obtain ⟨_,_,_,_,send,record,poly,stop⟩ :=
    ProgramReader.all_eight_required_resolved_controls_use_the_single_reader
  have lift {u m : Nat} (x : Program u m) (got : ProgramReader.Exact x) : Exact x :=
    previous_certified_models_keep_the_identical_published_readback _
      (MaskedReader.no_previously_proved_checked_results_are_lost _ got)
  exact ⟨b,e,o,s,t,p,r,f,k,lift _ send,lift _ record,lift _ poly,lift _ stop⟩

set_option maxHeartbeats 3000000 in
theorem literal_application_in_an_operation_arm_is_rejected_for_an_independent_reason :
    let p := Program.ground (n := 1) badCallee
    CandidateF p ∧ read p = none ∧ (advance dataLayer p (prepare p)).isRejected = true ∧
      ∀ out, ¬ Typed p () out := by
  have bad : Yulang.I146.C700.Certified.negative (Program.ground (n := 1) badCallee) = true := rfl
  exact ⟨by decide +kernel,rfl,rfl,fun out =>
    Yulang.I146.C700.Certified.negative_models _ bad () out⟩

set_option maxHeartbeats 3000000 in
theorem broader_old_grammar_alone_cannot_decide_this_reader :
    let p := Program.ground (n := 1) outwardCapture
    CandidateF p ∧ read p = none ∧
      (C690.EntryPoint.original p).Holds () result ∧
      advance Yulang.I146.C701.Signed.Higher.knownSlices p (prepare p) = prepare p := by
  have fixed := Yulang.I146.C701.Boundary.outward_capture_keeps_original_residual
  exact ⟨Yulang.I146.C701.Boundary.actual_outward_capture_does_not_join_yet.1,rfl,fixed.2,fixed.1⟩

theorem compare_an_actual_ground_resume_without_reconstructing_the_incoming_packet
    (i : Input s) (p : Program s 1) (eq : p = Program.ground i)
    (old : Residual p) (received : C695.legacy p = .deferred old) (allowed : CandidateF p)
    (shown : Exact p) :
    ∃ (r : Readback (Port 1)), read p = some r ∧ C695.legacy p = .deferred old ∧
      (∃ real : InternalReceipt i (eq ▸ old), resumeInternal i (eq ▸ old) = some real) ∧
      ∀ out, old.Holds (eq.symm ▸ ()) out ↔ Published p (eq.symm ▸ ()) r out := by
  subst p
  obtain ⟨r,found,cmp⟩ := shown
  refine ⟨r,found,received,any_deferred_compiles_internal i old allowed,fun out => ?_⟩
  exact (C690.Rejection.deferred_models old () out).trans (cmp () out)

end Yulang.I146.C703.FixedReader
