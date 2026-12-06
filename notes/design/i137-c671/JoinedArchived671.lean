import UnchangedNormal671
import FrozenBridge670

namespace Dots.I137.C671
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669 Dots.I137.C670
open FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

def withJoinedGuard (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery) :
    Option Pilot650 :=
  runWithDiagnosticGuard (fun _ _ => (admitOriginal (withArchivedSites port q) files q).isSome)
    (files.map asOriginal) (asQuery q)

theorem joined_model_keeps_the_actual_archived_normal_backend
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery) (x : Pilot648) :
    withJoinedGuard port files q = some (.resolved x) ↔
      runPilot651 (files.map asOriginal) (asQuery q) = some (.resolved x) :=
  replacement_never_changes_resolved_answer _ _ _ _

theorem joined_model_agrees_with_diagnostic_projection
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (d : MethodFault) (ds : List MethodFault) :
    withJoinedGuard port files q = some (.staticRejected (d::ds)) ↔
      repairedProjected port files q = some (.diagnostic (d::ds)) := by
  rw [withJoinedGuard,exact_scanner_and_replacement_gate,repairedProjected,run_diagnostic_exact,
      WrittenOutcome,frozen650_static_exact]
  change (readMethodFaults (files.map asOriginal) (asQuery q) = some (d::ds) ∧
      (admitOriginal (withArchivedSites port q) files q).isSome = true) ↔
    ((readMethodFaults (files.map asOriginal) (asQuery q) = some (d::ds) ∧ d::ds ≠ []) ∧
      d::ds ≠ [] ∧ ∃ out, OriginalAdmitted (withArchivedSites port q) files q out)
  simp [Option.isSome_iff_exists,admit_original_exact]

theorem joined_model_submissions_require_exact_constructor_and_payload
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (c d : Pilot650) (hc : decide (withJoinedGuard port files q = some c) = true)
    (hd : decide (withJoinedGuard port files q = some d) = true) : c = d :=
  Option.some.inj ((of_decide_eq_true hc).symm.trans (of_decide_eq_true hd))
  
#print axioms joined_model_keeps_the_actual_archived_normal_backend
#print axioms joined_model_agrees_with_diagnostic_projection
#print axioms joined_model_submissions_require_exact_constructor_and_payload
end Dots.I137.C671
