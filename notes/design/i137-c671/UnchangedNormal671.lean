import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Goal651

namespace Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

/-- Replace only the guard on the archived diagnostic route, not the
original resolver, wire construction, source trace, or static scanner. -/
def runWithDiagnosticGuard (gate : List OriginalFile → OriginalOccurrence → Bool)
    (files : List OriginalFile) (q : OriginalOccurrence) : Option Pilot650 := do
  let r ← runPilot650 files q
  match r with
  | .resolved _ => some r
  | .staticRejected _ => if gate files q then some r else none

def checkWithDiagnosticGuard (gate : List OriginalFile → OriginalOccurrence → Bool)
    (files : List OriginalFile) (q : OriginalOccurrence) (candidate : Pilot650) : Bool :=
  decide (runWithDiagnosticGuard gate files q = some candidate)

theorem original_c651_guard_is_exact :
    runWithDiagnosticGuard occurrenceGuard = runPilot651 := rfl

theorem replacement_never_changes_resolved_answer
    (gate : List OriginalFile → OriginalOccurrence → Bool)
    (files : List OriginalFile) (q : OriginalOccurrence) (a : Pilot648) :
    runWithDiagnosticGuard gate files q = some (.resolved a) ↔
      runPilot651 files q = some (.resolved a) := by
  rw [← original_c651_guard_is_exact]
  cases h : runPilot650 files q with
  | none => simp [runWithDiagnosticGuard,h]
  | some r =>
    cases r with
    | resolved b => simp [runWithDiagnosticGuard,h]
    | staticRejected fs =>
      by_cases a : gate files q = true <;> by_cases b : occurrenceGuard files q = true <;>
        simp [runWithDiagnosticGuard,h,a,b]

theorem replacement_never_changes_resolved_submission
    (gate : List OriginalFile → OriginalOccurrence → Bool)
    (files : List OriginalFile) (q : OriginalOccurrence) (a : Pilot648) :
    checkWithDiagnosticGuard gate files q (.resolved a) =
      checkPilot651 files q (.resolved a) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [checkWithDiagnosticGuard,checkPilot651,decide_eq_true_eq] using
    replacement_never_changes_resolved_answer gate files q a

theorem exact_scanner_and_replacement_gate
    (gate : List OriginalFile → OriginalOccurrence → Bool) (files : List OriginalFile)
    (q : OriginalOccurrence) (d : MethodFault) (ds : List MethodFault) :
    runWithDiagnosticGuard gate files q = some (.staticRejected (d::ds)) ↔
      readMethodFaults files q = some (d::ds) ∧ gate files q = true := by
  unfold runWithDiagnosticGuard runPilot650
  cases h : readMethodFaults files q with
  | none => simp
  | some fs =>
    cases fs with
    | nil => cases runPilot648 files q <;> simp
    | cons x xs => by_cases g : gate files q = true <;> simp [g]

#print axioms original_c651_guard_is_exact
#print axioms replacement_never_changes_resolved_answer
#print axioms replacement_never_changes_resolved_submission
#print axioms exact_scanner_and_replacement_gate
end Dots.I137.C671.FullArchive
