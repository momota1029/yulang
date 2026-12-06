import OrderedNativeBridge672
import ArchivedDomain671

namespace Dots.I137.C672.Ordered
open Dots.I137.C672 Dots.I137.C671 Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

def CompleteSourceResult (files : List OriginalFile) (q : OriginalOccurrence)
    (writtenOccurrence : List OriginalFile → OriginalOccurrence → Prop) : Pilot650 → Prop
  | .resolved a => ResultWritten650 files q (.resolved a)
  | .staticRejected ds => OrderedNativeWritten files q writtenOccurrence ds

theorem complete_ordered_result_refines_independent_original_result
    (files : List OriginalFile) (q : OriginalOccurrence)
    (occ : List OriginalFile → OriginalOccurrence → Prop) (o : Pilot650)
    (source : CompleteSourceResult files q occ o) : WithWrittenSyntax occ files q o := by
  cases o with
  | resolved a => exact ⟨source,trivial⟩
  | staticRejected ds =>
    exact strengthened_ordered_diagnostic_refines_the_frozen_written_result _ _ _ _ source

theorem guarded_accepted_results_have_the_ordered_original_relation
    (files : List OriginalFile) (q : OriginalOccurrence)
    (g : List OriginalFile → OriginalOccurrence → Bool)
    (occ : List OriginalFile → OriginalOccurrence → Prop)
    (reflects : GuardReflectsNonempty files q g occ)
    (o : Pilot650) (ok : checkWithDiagnosticGuard g files q o = true) :
    CompleteSourceResult files q occ o := by
  cases o with
  | staticRejected ds =>
    exact (guarded_packet_iff_exact_order_and_native_condition _ _ _ _ reflects _).mp ok
  | resolved a =>
    have preserved := (replacement_never_changes_resolved_answer g files q a).mp
      (of_decide_eq_true ok)
    have original := (replacement_never_changes_resolved_answer (fun _ _ => true) files q a).mpr preserved
    have source := replacement_keeps_old_source_and_needs_written_syntax_only_on_diagnostic
      (fun _ _ => True) (fun _ _ => true) files q (fun _ => trivial) (.resolved a)
      (decide_eq_true original)
    exact source.1

noncomputable def everywhereAt
    (files : List OriginalFile) (q : OriginalOccurrence)
    (occ : List OriginalFile → OriginalOccurrence → Prop) :
    List OriginalFile → OriginalOccurrence → Bool :=
  fun _ _ => @decide (occ files q) (Classical.propDecidable _)

theorem same_guard_operation_with_only_diagnostic_reflection
    (files : List OriginalFile) (q : OriginalOccurrence)
    (g : List OriginalFile → OriginalOccurrence → Bool)
    (occ : List OriginalFile → OriginalOccurrence → Prop)
    (reflects : GuardReflectsNonempty files q g occ) :
    runWithDiagnosticGuard g files q = runWithDiagnosticGuard (everywhereAt files q occ) files q := by
  cases result : runPilot650 files q with
  | none => simp [runWithDiagnosticGuard,result]
  | some o =>
    cases o with
    | resolved a => simp [runWithDiagnosticGuard,result]
    | staticRejected ds =>
      obtain ⟨nonempty,original⟩ := (base_exact_ordered_acceptance _ _ _).mp result
      have same : g files q = everywhereAt files q occ files q := by
        apply Bool.eq_iff_iff.mpr
        simpa only [everywhereAt,decide_eq_true_eq] using reflects ds nonempty original
      simp [runWithDiagnosticGuard,result,same]

theorem ordered_source_domain_and_accepted_original_output_are_equivalent
    (files : List OriginalFile) (q : OriginalOccurrence)
    (g : List OriginalFile → OriginalOccurrence → Bool)
    (occ : List OriginalFile → OriginalOccurrence → Prop)
    (reflects : GuardReflectsNonempty files q g occ) :
    DomainWithWrittenSyntax occ files q ↔
      ∃ o, CompleteSourceResult files q occ o ∧ checkWithDiagnosticGuard g files q o = true := by
  have e := same_guard_operation_with_only_diagnostic_reflection files q g occ reflects
  have canonical := archived_domain_equivalence_from_fixed_gate_relation occ (everywhereAt files q occ)
    files q (by simp [everywhereAt])
  have checkSwap (o : Pilot650) :
      checkWithDiagnosticGuard g files q o =
        checkWithDiagnosticGuard (everywhereAt files q occ) files q o := by
    simp only [checkWithDiagnosticGuard,e]
  constructor
  · intro domain
    obtain ⟨o,_,verified⟩ := canonical.mp domain
    have check : checkWithDiagnosticGuard g files q o = true := (checkSwap o).trans verified
    exact ⟨o,guarded_accepted_results_have_the_ordered_original_relation _ _ _ _ reflects _ check,check⟩
  · rintro ⟨o,source,checked⟩
    exact canonical.mpr ⟨o,complete_ordered_result_refines_independent_original_result _ _ _ _ source,
      (checkSwap o).symm.trans checked⟩

#print axioms complete_ordered_result_refines_independent_original_result
#print axioms guarded_accepted_results_have_the_ordered_original_relation
#print axioms same_guard_operation_with_only_diagnostic_reflection
#print axioms ordered_source_domain_and_accepted_original_output_are_equivalent
end Dots.I137.C672.Ordered
