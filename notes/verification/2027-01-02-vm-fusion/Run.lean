/-! The dispatcher has already selected the first instruction, including any
    preparation at its PC. The remaining list is the visible suffix up to
    the session end. No assumption is made about the prefix or entry PC. -/
namespace ScriptRun

inductive Tag where
  | listOp | select | set | other

-- A later List::Select must return to the dispatcher for tape preparation.
def follows : Tag → Tag → Bool
  | .listOp, .listOp | .select, .listOp | .set, .set => true
  | _, _ => false

variable {Op S E R : Type} (tag : Op → Tag)
  (step : Nat → Op → S → Except (E × S) S)
  (stop : Nat → E → S → R) (resume : Nat → S → List Op → R)

-- S can include observations, saved choices, walks and memo state.
-- step and stop see the instruction index. resume sees the next index.
-- Dispatch a prescribed prefix one instruction at a time.
def dispatch (pc : Nat) (s : S) (rest : List Op) : List Op → R
  | [] => resume pc s rest
  | op :: ops =>
    match step pc op s with
    | .error (e, t) => stop pc e t
    | .ok t => dispatch (pc + 1) t rest ops

-- The local loop looks at one successor only after a successful step.
def run (kind : Tag) (pc : Nat) (s : S) (op : Op) (tail : List Op) : R :=
  match step pc op s with
  | .error (e, t) => stop pc e t
  | .ok t =>
    match tail with
    | [] => resume (pc + 1) t []
    | next :: more =>
      if follows kind (tag next) then run kind (pc + 1) t next more
      else resume (pc + 1) t (next :: more)

-- The same per-instruction semantics are a premise. This compares the
-- dispatch schedules, including first failure and the untouched suffix.
theorem run_exact (kind : Tag) (pc : Nat) (s : S) (op : Op) (tail : List Op) :
    run tag step stop resume kind pc s op tail =
      dispatch step stop resume pc s (tail.dropWhile (follows kind ∘ tag))
        (op :: tail.takeWhile (follows kind ∘ tag)) := by
  induction tail generalizing pc s op with
  | nil => simp [run, dispatch]
  | cons next more ih =>
    rw [run, dispatch]
    cases h : follows kind (tag next) <;>
      simp [List.takeWhile, List.dropWhile, h, ih, dispatch]

#print axioms run_exact
end ScriptRun
