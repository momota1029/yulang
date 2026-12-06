import ArchivedDomain671
import JoinedArchived671
import DiagnosticCompleteness671

namespace Dots.I137.C671
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669 Dots.I137.C670
open FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

theorem two_guards_need_agree_only_on_the_diagnostic_arm
    (g h : List OriginalFile → OriginalOccurrence → Bool)
    (files : List OriginalFile) (q : OriginalOccurrence)
    (eq : ∀ ds, runPilot650 files q = some (.staticRejected ds) →
       g files q = h files q) :
    runWithDiagnosticGuard g files q = runWithDiagnosticGuard h files q := by
  cases e : runPilot650 files q with
  | none => simp [runWithDiagnosticGuard,e]
  | some r =>
    cases r with
    | resolved a => simp [runWithDiagnosticGuard,e]
    | staticRejected ds => simp [runWithDiagnosticGuard,e,eq ds e]

def calibratedGuard (port : FrontEnd Product) (files : List OriginalPayload)
    (q : OccurrenceQuery) : Bool :=
  match frozenFaults files q with
  | some (_::_) => (admitOriginal (withArchivedSites port q) files q).isSome
  | _ => (readRawScoped files q).isSome

theorem calibrated_guard_reads_raw_under_diagnostic_only_completeness
    (port : FrontEnd Product) (h : DiagnosticCompletenessObligation port)
    (files : List OriginalPayload) (q : OccurrenceQuery) :
    calibratedGuard port files q = true ↔ RawScopedSpelling files q := by
  cases a : frozenFaults files q with
  | none => simp [calibratedGuard,a,raw_scoped_reader_exact]
  | some fs =>
    cases fs with
    | nil => simp [calibratedGuard,a,raw_scoped_reader_exact]
    | cons d rest =>
      have existsPacket : OldNonemptyPacket files q := ⟨d::rest,a,by simp⟩
      simp only [calibratedGuard,a,Option.isSome_iff_exists,← host_match_iff_exact_admission]
      exact ⟨host_witness_implies_pure_original_spelling _ _ _,fun w => h files q w existsPacket⟩

theorem calibrating_the_guard_on_clean_or_failed_inputs_cannot_change_the_result
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery) :
    withJoinedGuard port files q =
      runWithDiagnosticGuard (fun _ _ => calibratedGuard port files q)
        (files.map asOriginal) (asQuery q) := by
  apply two_guards_need_agree_only_on_the_diagnostic_arm
  intro ds result
  have h : checkPilot650 (files.map asOriginal) (asQuery q) (.staticRejected ds) = true :=
    decide_eq_true result
  obtain ⟨ne,scanner⟩ := (check650_diagnostic_iff _ _ _).mp h
  change frozenFaults files q = some ds at scanner
  cases ds with
  | nil => exact False.elim (ne rfl)
  | cons a as => simp [calibratedGuard,scanner]

/-- This is a transfer theorem, not a freeze or a conformance proof.
Only the exact nonempty diagnostic slice still needs a native product. -/
theorem original_domain_and_composed_result_under_diagnostic_only_completeness
    (port : FrontEnd Product) (h : DiagnosticCompletenessObligation port)
    (files : List OriginalPayload) (q : OccurrenceQuery) :
    DomainWithWrittenSyntax (fun _ _ => RawScopedSpelling files q)
      (files.map asOriginal) (asQuery q) ↔
    ∃ candidate, WithWrittenSyntax (fun _ _ => RawScopedSpelling files q)
        (files.map asOriginal) (asQuery q) candidate ∧
      withJoinedGuard port files q = some candidate := by
  rw [calibrating_the_guard_on_clean_or_failed_inputs_cannot_change_the_result]
  have eq := archived_domain_equivalence_from_fixed_gate_relation
    (fun _ _ => RawScopedSpelling files q) (fun _ _ => calibratedGuard port files q)
    (files.map asOriginal) (asQuery q)
    (calibrated_guard_reads_raw_under_diagnostic_only_completeness _ h _ _)
  simpa only [checkWithDiagnosticGuard,decide_eq_true_eq] using eq

#print axioms two_guards_need_agree_only_on_the_diagnostic_arm
#print axioms calibrated_guard_reads_raw_under_diagnostic_only_completeness
#print axioms calibrating_the_guard_on_clean_or_failed_inputs_cannot_change_the_result
#print axioms original_domain_and_composed_result_under_diagnostic_only_completeness
end Dots.I137.C671
