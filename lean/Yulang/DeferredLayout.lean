import Std

/-! Local replay for a fixed occurrence and cycle detection for an entire
book. The host fixes the document, captures, label index and fonts. -/
namespace Yulang.DeferredLayout

/-- A terminating read-only computation. A reply can choose later queries. -/
inductive Box (Q A R : Type) where
  | done (result : R)
  | ask (query : Q) (next : A → Box Q A R)

variable {Q A R S : Type}

def observe (answers : Q → A) : Box Q A R → List (Q × A) × R
  | .done r => ([], r)
  | .ask q next =>
    let rest := observe answers (next (answers q))
    ((q, answers q) :: rest.1, rest.2)

/-- Rechecking the previous path suffices even when the next query
depends on an earlier reply. The result includes the new path itself. -/
theorem replay (old fresh : Q → A) (b : Box Q A R)
    (same : ∀ pair ∈ (observe old b).1, fresh pair.1 = pair.2) :
    observe fresh b = observe old b := by
  induction b with
  | done => rfl
  | ask q next ih =>
    have head : fresh q = old q := same (q, old q) (by simp [observe])
    have tail := ih (old q) (fun pair h => same pair (by simp [observe, h]))
    simp only [observe, head, tail]

/-- Each step uses a single page snapshot for all occurrences, including
the outline. No assumption about the monotonicity of the dimensions. -/
def run (step : S → S) (s : S) : Nat → S
  | 0 => s
  | n + 1 => step (run step s n)

/-- A repeated global state with a changing successor precludes every
later fixed point. A budget overrun provides no such witness. -/
theorem oscillation (step : S → S) (s : S) (period : Nat)
    (positive : 0 < period) (cycle : run step s period = s)
    (changed : step s ≠ s) (n : Nat) :
    step (run step s n) ≠ run step s n := by
  have repeats (k : Nat) : run step s (period + k) = run step s k := by
    induction k with
    | zero => exact cycle
    | succ k ih => rw [Nat.add_succ, run, ih, run]
  induction n with
  | zero => exact changed
  | succ n ih =>
    intro fixed
    have later (k : Nat) : run step s (n + 1 + k) = run step s (n + 1) := by
      induction k with
      | zero => rfl
      | succ k h => rw [Nat.add_succ, run, h, fixed]
    have back := later (period - 1)
    rw [show n + 1 + (period - 1) = period + n by omega, repeats] at back
    exact ih back.symm

end Yulang.DeferredLayout
