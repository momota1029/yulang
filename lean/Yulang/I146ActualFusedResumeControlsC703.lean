import Yulang.I146ActualFusedResumePilotC703
import Yulang.I146ReaderCoverageAndResidualAuditC703

/-! Observable real outcomes of the provisional handoff. Missing
source certificates are shown as real preserved residuals, not
silently filled from a permissive older public reader. -/
namespace Yulang.I146.C703.ResumePilot

open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Outcome)
open Yulang.I144.C690.Controls (both echo send one field branchPair)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I145.C696.Controls (badCallee recordChoice)
open Yulang.I146.C698.Shared.Assembly (explicitStop)
open Yulang.I146.C701.Boundary (outwardCapture result)

theorem the_written_callback_completes_an_actual_defer_resume_round :
    let p : Program 1 1 := .family explicitStop
    admittedScope p = true ∧ start p = .deferred (original p) ∧
      ∃ scheme, run p = .returned [scheme] ∧ ∀ v out, (original p).Holds v out ↔ scheme.Up v out := by
  let p : Program 1 1 := .family explicitStop
  have source : admittedScope p = true := rfl
  have round := previously_returned_actual_residual_reaches_the_certified_scheme p source
  exact ⟨source,round.1,actualScheme p source,round.2.1,round.2.2⟩

theorem declared_identity_send_completes_an_actual_defer_resume_round :
    let p : Program 1 1 := .family send
    admittedScope p = true ∧ start p = .deferred (original p) ∧
      ∃ scheme, run p = .returned [scheme] ∧ ∀ v out, (original p).Holds v out ↔ scheme.Up v out := by
  let p : Program 1 1 := .family send
  have source : admittedScope p = true := rfl
  have round := previously_returned_actual_residual_reaches_the_certified_scheme p source
  exact ⟨source,round.1,actualScheme p source,round.2.1,round.2.2⟩

theorem all_existing_ground_data_examples_select_the_same_real_resume :
    ∀ i ∈ [one,field,branchPair,recordChoice],
      let p := Program.ground (n := 1) i
      ∃ scheme, run p = .returned [scheme] ∧
        ∀ out, (original p).Holds () out ↔ scheme.Up () out := by
  have source (i : Yulang.I142.C677.Input 1) (on : admittedScope (Program.ground (n := 1) i) = true) :
      ∃ scheme, run (Program.ground (n := 1) i) = .returned [scheme] ∧
        ∀ out, (original (Program.ground (n := 1) i)).Holds () out ↔ scheme.Up () out := by
    let p := Program.ground (n := 1) i
    have got := previously_returned_actual_residual_reaches_the_certified_scheme p on
    exact ⟨actualScheme p on,got.2.1,got.2.2 ()⟩
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact source _ rfl

theorem real_pilot_rejects_the_bad_literal_callee_with_an_independent_proof :
    let p := Program.ground (n := 1) badCallee
    (run p).isRejected = true ∧ ∀ out, ¬ Typed p () out :=
  ⟨rfl,fun out => a_rejection_is_backed_by_a_separate_semantic_refutation (Program.ground (n := 1) badCallee) rfl () out⟩

theorem missing_ground_let_handler_scope_is_a_real_deferred_output :
    let p := Program.ground (n := 1) both
    admittedScope p = false ∧ run p = .deferred (original p) ∧
      FusedReader.Exact p := by
  let p := Program.ground (n := 1) both
  exact ⟨rfl,rfl,FusedReader.a_checked_staged_result_transfers_to_the_actual_fused_entry p
    FixedReader.all_inherited_positive_ground_controls_have_a_real_readback.1⟩

theorem a_typed_outward_application_retains_its_real_incoming_residual :
    let p := Program.ground (n := 1) outwardCapture
    run p = .deferred (original p) ∧ (original p).Holds () result := by
  have saved := Yulang.I146.C701.Boundary.outward_capture_keeps_original_residual.2
  exact ⟨rfl,saved⟩

end Yulang.I146.C703.ResumePilot
