import DiagnosticPacket671

namespace Dots.I137.C671
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669 Dots.I137.C670
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133 (MethodFault)

def OldNonemptyPacket (files : List OriginalPayload) (q : OccurrenceQuery) : Prop :=
  ∃ fs : List MethodFault, frozenFaults files q = some fs ∧ fs ≠ []

/-- For the diagnostic half, matching a native product is only an open
obligation for source requests having a nonempty archived scanner packet.
The normal backend remains a different proof obligation. -/
def DiagnosticCompletenessObligation (port : FrontEnd Product) : Prop :=
  ∀ files q, RawScopedSpelling files q → OldNonemptyPacket files q → HeldHostMatch port files q

theorem native_completeness_implies_diagnostic_completeness (port : FrontEnd Product)
    (full : NativeCompletenessObligation port) : DiagnosticCompletenessObligation port := by
  intro files q spelling _
  exact full files q spelling

theorem function_exact_on_nonempty_static_slice (port : FrontEnd Product) :
    DiagnosticCompletenessObligation port ↔
    ∀ files q fs, checkProjected port files q (.diagnostic fs) = true ↔
      frozenFaults files q = some fs ∧ fs ≠ [] ∧ RawScopedSpelling files q := by
  constructor
  · intro h files q fs
    constructor
    · intro report
      obtain ⟨f,nonempty,matched⟩ := submitted_packet_matches_exact_old_scanner _ _ _ _ report
      exact ⟨f,nonempty,host_witness_implies_pure_original_spelling _ _ _ matched⟩
    · rintro ⟨f,nonempty,spelling⟩
      exact exact_scanner_plus_host_match_suffices _ _ _ _ f nonempty
        (h files q spelling ⟨fs,f,nonempty⟩)
  · rintro h files q spelling ⟨fs, f,nonempty⟩
    exact (submitted_packet_matches_exact_old_scanner _ _ _ _
      ((h files q fs).mpr ⟨f,nonempty,spelling⟩)).2.2

theorem diagnostic_completeness_iff_run_on_the_written_nonempty_slice (port : FrontEnd Product) :
    DiagnosticCompletenessObligation port ↔
    ∀ files q fs, repairedProjected port files q = some (.diagnostic fs) ↔
      frozenFaults files q = some fs ∧ fs ≠ [] ∧ RawScopedSpelling files q := by
  rw [function_exact_on_nonempty_static_slice]
  constructor <;> (intro h files q fs; simpa only [projected_check_matches_repaired_execution] using h files q fs)

theorem absence_of_static_packet_rules_out_diagnostic_independent_of_native
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (h : ¬OldNonemptyPacket files q) (fs : List MethodFault) :
    checkProjected port files q (.diagnostic fs) = false := by
  cases e : checkProjected port files q (.diagnostic fs) with
  | false => rfl
  | true =>
    obtain ⟨f,nonempty,_⟩ := submitted_packet_matches_exact_old_scanner _ _ _ _ e
    exact False.elim (h ⟨fs,f,nonempty⟩)

#print axioms native_completeness_implies_diagnostic_completeness
#print axioms function_exact_on_nonempty_static_slice
#print axioms diagnostic_completeness_iff_run_on_the_written_nonempty_slice
#print axioms absence_of_static_packet_rules_out_diagnostic_independent_of_native
end Dots.I137.C671
