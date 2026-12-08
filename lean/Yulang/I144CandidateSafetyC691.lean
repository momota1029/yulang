import Yulang.I144BinderControlsC691

/-! New internal candidates may add a model only in the pending case.
They cannot turn a finite-validation failure into a source rejection. -/
namespace Yulang.I144.C691.CandidateSafety
open C690.Fragment (Program F test)
open C690.Interface (Typed Valuation)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689

def composedRejected : {i : Program s n} → Composed.NextOutcome i → Bool
  | _,.plan _ _ => false
  | _,.inherited old => old.isRejected

def closedRejected : {i : Program s n} → ClosedLambda.Stage i → Bool
  | _,.lambda _ _ => false
  | _,.before old => composedRejected old

def boundRejected : {i : Program s n} → BoundLambda.Stage i → Bool
  | _,.plan _ _ => false
  | _,.before old => closedRejected old

theorem candidate_rejection {i : Program s n} (x : BoundLambda.Stage i) (yes : boundRejected x = true) :
    ∀ v out, ¬ Typed i v out := by
  cases x with
  | plan => contradiction
  | before older =>
    cases older with
    | lambda => contradiction
    | before old =>
      cases old with
      | plan => contradiction
      | inherited base => exact outcome_rejection base yes

theorem off_fragment (i : Program s n) (off : test i = false) :
    BoundLambda.candidate i = .before (.before (.inherited (original i))) := by simp [BoundLambda.candidate,off]

theorem kept_residual_exact {i : Program s n} (p : Pending i) (v : Valuation i) (out : Computation) :
    p.original.Holds v out ↔ Typed i v out :=
  pending_exact p v out

theorem composing_keeps_computed (i : SymbolicEntry.Input n) (before : Outcome (Program.family (s := s) i))
    (hasReturn : before.results ≠ []) :
    Composed.extendFamily i before = .inherited before := by
  cases before <;> first | rfl | contradiction

theorem closed_keeps_computed (i : SymbolicEntry.Input n) (before : Composed.NextOutcome (Program.family (s := s) i))
    (hasReturn : before.results ≠ []) : ClosedLambda.step i before = .before before := by
  cases before with
  | plan => rfl
  | inherited base => cases base <;> first | rfl | contradiction

theorem bound_keeps_computed (i : SymbolicEntry.Input n) (before : ClosedLambda.Stage (Program.family (s := s) i))
    (hasReturn : before.results ≠ []) : BoundLambda.step i before = .before before := by
  cases before with
  | lambda => rfl
  | before old =>
    cases old with
    | plan => rfl
    | inherited base => cases base <;> first | rfl | contradiction

end Yulang.I144.C691.CandidateSafety
