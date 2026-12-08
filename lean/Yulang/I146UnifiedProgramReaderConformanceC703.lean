import Yulang.I146UnifiedProgramDraftReaderC703
import Yulang.I146C701CoverageBoundary

/-! Keep the eight required resolved-source cases on one checker and
compare the actual callback resume, with its genuine capture mask.
The theory still does not define a final supported fragment. -/
namespace Yulang.I146.C703.ProgramReader

open Core.PresenceGeneration (Comp)
open Yulang.I143.C689
open Yulang.I144
open C690.Fragment (Program)
open C690.Controls (both echo strip strip2 send)
open C690.Interface (Typed)
open C695 (Receipt)
open C695.FamilyHandoff (start run fixed_family authentic_models)
open Yulang.I146.C698.Shared (Readback saturated)
open Yulang.I146.C698.Shared.Assembly (Port explicitStop)
open Yulang.I146.C700.Conformance (eight_examples_currently_through_common_check callback_real_resume_still_matches)
open Yulang.I146.C701.Send (Sites)
open Yulang.I146.C701.Callback (Trace leaf old_guard_accepts_trace)
open Yulang.I146.C702.Records.UseModel (Tree)

variable {n key : Nat} {table : Yulang.I145.C697.Emitter.Table n}

def approvedTrace : Trace Yulang.I146.C701.Callback.tableOne 71 :=
  .leaf 0 ⟨71,0⟩ rfl rfl (.only [71]) rfl .unit

theorem approved_trace_has_the_literal_annotation : approvedTrace.input = explicitStop := rfl

theorem the_annotated_source_is_also_a_generic_family_trace :
    FamilyReader.Exact explicitStop := by
  rw [← approved_trace_has_the_literal_annotation]
  exact FamilyReader.shared_family_reader_preserves_every_same_mask_callback_case approvedTrace

theorem all_eight_required_resolved_controls_use_the_single_reader :
    Exact (Program.ground (n := 1) both) ∧
    Exact (Program.ground (n := 1) echo) ∧
    Exact (Program.ground (n := 1) strip) ∧
    Exact (Program.ground (n := 1) strip2) ∧
    Exact (Program.family (s := 1) send) ∧
    Exact (Program.family (s := 1) C693.Structural.RecordGap.raw) ∧
    Exact (Program.family (s := 1) C692.PolyControls.escapingInput) ∧
    Exact (Program.family (s := 1) explicitStop) := by
  obtain ⟨b,e,t,u,⟨r,found,all⟩,_,_,_⟩ := eight_examples_currently_through_common_check
  have equation : FamilyReader.readback (s := 1) send.table send.ast =
      Yulang.I146.C700.Profile.dataFirst (Program.family (s := 1) send) := rfl
  have sendExact : FamilyReader.Exact send := ⟨r,equation.trans found,all⟩
  exact ⟨ground_models_are_preserved _ b,ground_models_are_preserved _ e,ground_models_are_preserved _ t,
    ground_models_are_preserved _ u,family_models_are_preserved _ sendExact,
    family_models_are_preserved _ FamilyReader.old_captured_record_is_exact_at_the_same_family_entry,
    family_models_are_preserved _ FamilyReader.old_poly_identity_escape_is_exact_at_the_same_family_entry,
    family_models_are_preserved _ the_annotated_source_is_also_a_generic_family_trace⟩

theorem actual_extended_capture_program_is_not_a_registered_control
    (fs : Capture.Spine table) (t : Tree) (known : Capture.OneCaptured fs) :
    Exact (Program.family (s := 1) ⟨table,Capture.program fs t⟩) :=
  family_models_are_preserved _ (FamilyReader.the_shared_family_reader_covers_all_captured_record_trees fs t known)

theorem authentic_resume_and_the_reader_have_the_same_typed_models
    (i : SymbolicEntry.Input n) (ready : Exact (Program.family (s := 1) i))
    (oldScope : C690.Fragment.F (Program.family (s := 1) i)) :
    let p : Program 1 n := .family i
    ∃ (r : Receipt p) (shown : Readback (Port n)),
      start i = .deferred r.before ∧ run i = .resumed r ∧ read p = some shown ∧
      ∀ v out, (r.before.Holds v out ↔ Published p v shown out) ∧
        (r.plan.Up v out ↔ Published p v shown out) := by
  obtain ⟨r,ran,actual,_⟩ := fixed_family i oldScope
  obtain ⟨shown,compiled,all⟩ := ready
  refine ⟨r,shown,actual,ran,compiled,fun v out => ?_⟩
  have compare := (C690.Rejection.deferred_models r.before v out).trans (all v out)
  exact ⟨compare,((authentic_models i r ran).2 v out).symm.trans compare⟩

theorem any_same_mask_callback_trace_compares_to_the_real_resumed_packet
    (t : Trace table key) (consistent : Yulang.I146.C703.Capture.Scope.consistent table = true) :
    let p : Program 1 n := .family t.input
    ∃ (r : Receipt p) (shown : Readback (Port n)),
      start t.input = .deferred r.before ∧ run t.input = .resumed r ∧ read p = some shown ∧
      ∀ v out, (r.before.Holds v out ↔ Published p v shown out) ∧
        (r.plan.Up v out ↔ Published p v shown out) :=
  authentic_resume_and_the_reader_have_the_same_typed_models t.input
    (family_models_are_preserved _ (FamilyReader.shared_family_reader_preserves_every_same_mask_callback_case t))
    (old_guard_accepts_trace t consistent)

theorem annotated_callback_retains_the_actual_all_arity_comparison :
    ∃ (r : Receipt (Program.family (s := 1) explicitStop)) (shown : Readback (Port 1)),
      start explicitStop = .deferred r.before ∧ run explicitStop = .resumed r ∧
      read (Program.family (s := 1) explicitStop) = some shown ∧
      (∀ v out, (r.before.Holds v out ↔ ∃ ρ, shown.Up 1 ρ out) ∧
        (r.plan.Up v out ↔ ∃ ρ, shown.Up 1 ρ out)) ∧
      ∀ arity out,
        (∃ value tail, Comp.le Common.model (saturated [71] (.base .unit,Common.rowEmpty) value .unit tail) out) ↔
        ∃ ρ, shown.Up arity ρ out := by
  obtain ⟨r,shown,first,resumed,old,models,arities⟩ := callback_real_resume_still_matches
  have bridge : read (Program.family (s := 1) explicitStop) = Yulang.I146.C700.Profile.dataFirst
      (Program.family (s := 1) explicitStop) :=
    (there_is_one_checked_family_route explicitStop).trans
      (FamilyReader.callback_uses_the_same_existing_shared_tail_draft approvedTrace)
  exact ⟨r,shown,first,resumed,bridge.trans old,models,arities⟩

end Yulang.I146.C703.ProgramReader
