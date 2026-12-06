import UnchangedNormal671

namespace Dots.I137.C672
open Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

inductive Request where
  | done (accepted : Bool)
  | needNative
  deriving DecidableEq, Repr

def request (files : List OriginalFile) (q : OriginalOccurrence) (candidate : Pilot650) : Request :=
  match runPilot650 files q with
  | none => .done false
  | some (.resolved out) => .done (decide (.resolved out = candidate))
  | some (.staticRejected ds) => if .staticRejected ds = candidate then .needNative else .done false

def applyVerdict (r : Request) (native : Option Bool) : Option Bool :=
  match r with
  | .done b => some b
  | .needNative => native

/-- This is an effectful observation only when its answer can matter. -/
def execute (r : Request) (native : IO (Option Bool)) : IO (Option Bool) :=
  match r with
  | .done b => pure (some b)
  | .needNative => native

theorem native_is_requested_iff_exact_original_static_submission
    (files : List OriginalFile) (q : OriginalOccurrence) (candidate : Pilot650) :
    request files q candidate = .needNative ↔
      ∃ ds, runPilot650 files q = some (.staticRejected ds) ∧ candidate = .staticRejected ds := by
  cases e : runPilot650 files q with
  | none => simp [request,e]
  | some output =>
    cases output with
    | resolved out => simp [request,e]
    | staticRejected ds =>
      by_cases h : candidate = .staticRejected ds
      · simp [request,e,h]
      · have different : Pilot650.staticRejected ds ≠ candidate := Ne.symm h
        simp [request,e,h,different]

theorem known_native_answer_agrees_with_the_exact_archived_checker
    (files : List OriginalFile) (q : OriginalOccurrence) (candidate : Pilot650) (answer : Bool) :
    applyVerdict (request files q candidate) (some answer) =
      some (checkWithDiagnosticGuard (fun _ _ => answer) files q candidate) := by
  cases e : runPilot650 files q with
  | none => simp [request,e,applyVerdict,checkWithDiagnosticGuard,runWithDiagnosticGuard]
  | some output =>
    cases output with
    | resolved out => simp [request,e,applyVerdict,checkWithDiagnosticGuard,runWithDiagnosticGuard]
    | staticRejected ds =>
      by_cases equal : Pilot650.staticRejected ds = candidate
      · subst candidate
        cases answer <;> simp [request,e,applyVerdict,checkWithDiagnosticGuard,runWithDiagnosticGuard]
      · cases answer <;> simp [request,e,applyVerdict,checkWithDiagnosticGuard,runWithDiagnosticGuard,equal]

theorem unknown_only_for_the_exact_static_submission
    (files : List OriginalFile) (q : OriginalOccurrence) (candidate : Pilot650) :
    applyVerdict (request files q candidate) none = none ↔
      ∃ ds, runPilot650 files q = some (.staticRejected ds) ∧ candidate = .staticRejected ds := by
  rw [← native_is_requested_iff_exact_original_static_submission]
  cases request files q candidate <;> simp [applyVerdict]

theorem changing_native_answer_changes_result_iff_native_needed
    (files : List OriginalFile) (q : OriginalOccurrence) (candidate : Pilot650) :
    (checkWithDiagnosticGuard (fun _ _ => true) files q candidate ≠
      checkWithDiagnosticGuard (fun _ _ => false) files q candidate) ↔
    request files q candidate = .needNative := by
  have a := known_native_answer_agrees_with_the_exact_archived_checker files q candidate true
  have b := known_native_answer_agrees_with_the_exact_archived_checker files q candidate false
  constructor
  · intro diff
    cases h : request files q candidate with
    | done v =>
      simp [h,applyVerdict] at a b
      exact False.elim (diff (a.symm.trans b))
    | needNative => rfl
  · intro h eq
    simp only [h,applyVerdict,Option.some.injEq] at a b
    exact Bool.noConfusion (a.trans (eq.trans b.symm))

theorem no_effectful_read_if_result_is_independent (native : IO (Option Bool)) (b : Bool) :
    execute (.done b) native = pure (some b) := rfl

#print axioms native_is_requested_iff_exact_original_static_submission
#print axioms known_native_answer_agrees_with_the_exact_archived_checker
#print axioms unknown_only_for_the_exact_static_submission
#print axioms changing_native_answer_changes_result_iff_native_needed
#print axioms no_effectful_read_if_result_is_independent
end Dots.I137.C672
