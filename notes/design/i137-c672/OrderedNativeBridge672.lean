import OrderedFaults672
import Demand672
import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Proof650

namespace Dots.I137.C672.Ordered
open Dots.I137.C672 Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

def GuardReflectsNonempty
    (files : List OriginalFile) (q : OriginalOccurrence)
    (g : List OriginalFile → OriginalOccurrence → Bool)
    (writtenOccurrence : List OriginalFile → OriginalOccurrence → Prop) : Prop :=
  ∀ ds, ds ≠ [] → OrderedStaticSource files q ds → (g files q = true ↔ writtenOccurrence files q)

def OrderedNativeWritten
    (files : List OriginalFile) (q : OriginalOccurrence)
    (writtenOccurrence : List OriginalFile → OriginalOccurrence → Prop) (ds : List MethodFault) : Prop :=
  ds ≠ [] ∧ OrderedStaticSource files q ds ∧ writtenOccurrence files q

theorem base_exact_ordered_acceptance (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) :
    runPilot650 files q = some (.staticRejected ds) ↔
      ds ≠ [] ∧ OrderedStaticSource files q ds := by
  rw [← ordered_static_source_iff_complete_archived_scanner_output]
  simpa only [checkPilot650,decide_eq_true_eq] using check650_diagnostic_iff files q ds

theorem the_only_submissions_that_need_acquisition_are_ordered_original_diagnostics
    (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault) :
    request files q (.staticRejected ds) = .needNative ↔
      ds ≠ [] ∧ OrderedStaticSource files q ds := by
  rw [native_is_requested_iff_exact_original_static_submission,← base_exact_ordered_acceptance]
  constructor
  · rintro ⟨listed,old,eq⟩
    have same : ds = listed := Pilot650.staticRejected.inj eq
    simpa [same] using old
  · intro h
    exact ⟨ds,h,rfl⟩

theorem guarded_packet_iff_exact_order_and_native_condition
    (files : List OriginalFile) (q : OriginalOccurrence)
    (g : List OriginalFile → OriginalOccurrence → Bool)
    (writtenOccurrence : List OriginalFile → OriginalOccurrence → Prop)
    (agrees : GuardReflectsNonempty files q g writtenOccurrence) (ds : List MethodFault) :
    checkWithDiagnosticGuard g files q (.staticRejected ds) = true ↔
      OrderedNativeWritten files q writtenOccurrence ds := by
  cases ds with
  | nil =>
    have noBase : runPilot650 files q ≠ some (.staticRejected []) := by
      intro eq
      exact ((base_exact_ordered_acceptance _ _ _).mp eq).1 rfl
    have noScan : runWithDiagnosticGuard g files q ≠ some (.staticRejected []) := by
      intro known
      cases e : runPilot650 files q with
      | none => simp [runWithDiagnosticGuard,e] at known
      | some r =>
        cases r with
        | resolved a => simp [runWithDiagnosticGuard,e] at known
        | staticRejected fs =>
          by_cases b : g files q = true <;> simp [runWithDiagnosticGuard,e,b] at known
          exact noBase (by simpa [known] using e)
    simp [OrderedNativeWritten,checkWithDiagnosticGuard,noScan]
  | cons d ds =>
    simp only [checkWithDiagnosticGuard,decide_eq_true_eq,
      exact_unconditionally_ordered_scanner_and_conditional_syntax_gate,OrderedNativeWritten]
    exact ⟨fun ⟨p,h⟩ => ⟨by simp,p,(agrees _ (by simp) p).mp h⟩,
      fun ⟨ne,p,h⟩ => ⟨p,(agrees _ ne p).mpr h⟩⟩

theorem strengthened_ordered_diagnostic_refines_the_frozen_written_result
    (files : List OriginalFile) (q : OriginalOccurrence)
    (writtenOccurrence : List OriginalFile → OriginalOccurrence → Prop)
    (ds : List MethodFault) (written : OrderedNativeWritten files q writtenOccurrence ds) :
    ResultWritten650 files q (.staticRejected ds) ∧ writtenOccurrence files q := by
  obtain ⟨nonempty,static,word⟩ := written
  have scanner := (base_exact_ordered_acceptance _ _ _).mpr ⟨nonempty,static⟩
  exact ⟨check650_reverse files q _ (decide_eq_true scanner),word⟩

theorem nonordered_packet_is_rejected_with_every_implemented_gate
    (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) (bad : ¬ OrderedStaticSource files q ds)
    (g : List OriginalFile → OriginalOccurrence → Bool) :
    checkWithDiagnosticGuard g files q (.staticRejected ds) = false := by
  have requires := the_only_submissions_that_need_acquisition_are_ordered_original_diagnostics files q ds
  have notDemand : request files q (.staticRejected ds) ≠ .needNative := by
    intro yes
    exact bad (requires.mp yes).2
  cases e : request files q (.staticRejected ds) with
  | needNative => exact False.elim (notDemand e)
  | done answer =>
    have k := known_native_answer_agrees_with_the_exact_archived_checker files q (.staticRejected ds)
      (g files q)
    simp only [e,applyVerdict,Option.some.injEq] at k
    have other := known_native_answer_agrees_with_the_exact_archived_checker files q (.staticRejected ds) false
    simp only [e,applyVerdict,Option.some.injEq] at other
    have rejected : checkWithDiagnosticGuard (fun _ _ => false) files q (.staticRejected ds) = false := by
      cases z : runPilot650 files q with
      | none => simp [checkWithDiagnosticGuard,runWithDiagnosticGuard,z]
      | some r => cases r <;> simp [checkWithDiagnosticGuard,runWithDiagnosticGuard,z]
    have replace : checkWithDiagnosticGuard g files q (.staticRejected ds) =
        checkWithDiagnosticGuard (fun _ _ => g files q) files q (.staticRejected ds) := rfl
    exact replace.trans (k.symm.trans (other.trans rejected))

#print axioms base_exact_ordered_acceptance
#print axioms the_only_submissions_that_need_acquisition_are_ordered_original_diagnostics
#print axioms guarded_packet_iff_exact_order_and_native_condition
#print axioms strengthened_ordered_diagnostic_refines_the_frozen_written_result
#print axioms nonordered_packet_is_rejected_with_every_implemented_gate
end Dots.I137.C672.Ordered
