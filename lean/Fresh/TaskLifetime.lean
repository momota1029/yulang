import Std

/-! Draft model for the structured host experiments. A slot is one
    suspension of one child. Reusing a slot requires a new generation.
    There is no scheduler preemption and no new surface operation. -/
namespace Fresh.TaskLifetime

structure Ticket where
  owner : Nat
  child : Nat
  generation : Nat
  deriving DecidableEq, Repr

inductive Stage where
  | waiting | ready | running | stopping | closed
  deriving DecidableEq, Repr

inductive Event where
  | notify | stale | dispatch | finish | cancel | checkpoint | fail
  deriving DecidableEq, Repr

def deliver (owner received : Ticket) : Event :=
  if owner = received then .notify else .stale

def step : Stage → Event → Stage
  | .waiting, .notify => .ready
  | .ready, .dispatch => .running
  | .waiting, .cancel | .ready, .cancel => .closed
  | .running, .cancel => .stopping
  | .running, .finish | .stopping, .finish | .stopping, .checkpoint
  | .running, .fail | .stopping, .fail => .closed
  | s, _ => s

def wake (s : Stage) (e : Event) : Nat :=
  if s = .ready ∧ e = .dispatch then 1 else 0

def write (s : Stage) (e : Event) : Nat :=
  if s = .running ∧ e = .finish then 1 else 0

def release (s : Stage) (e : Event) : Nat :=
  if s ≠ .closed ∧ step s e = .closed then 1 else 0

def credit (s : Stage) : Nat := if s = .waiting ∨ s = .ready then 1 else 0
def retired (s : Stage) : Nat := if s = .closed then 1 else 0

structure Trace where
  stage : Stage
  resumes : Nat
  writes : Nat
  releases : Nat
  deriving Repr

def run (s : Stage) : List Event → Trace
  | [] => ⟨s, 0, 0, 0⟩
  | e :: es =>
    let next := run (step s e) es
    ⟨next.stage, wake s e + next.resumes, write s e + next.writes, release s e + next.releases⟩

theorem stale_notification (s : Stage) (t u : Ticket) (h : t ≠ u) :
    step s (deliver t u) = s := by
  cases s <;> simp [deliver, h, step]

theorem closed (es : List Event) : run .closed es = ⟨.closed, 0, 0, 0⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [run, step, wake, write, release, ih]

-- A completion can be delivered twice, but the resumption cannot run twice.
theorem at_most_one_resume (s : Stage) (es : List Event) : (run s es).resumes ≤ credit s := by
  induction es generalizing s with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have h : wake s e + credit (step s e) ≤ credit s := by cases s <;> cases e <;> decide
    exact Nat.le_trans (Nat.add_le_add_left (ih (step s e)) (wake s e)) h

theorem release_balance (s : Stage) (es : List Event) :
    retired s + (run s es).releases = retired (run s es).stage := by
  induction es generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    have h : retired s + release s e = retired (step s e) := by cases s <;> cases e <;> decide
    simp only [run, ← Nat.add_assoc, h, ih]

def pendingWrite (s : Stage) : Nat := if s = .running then 1 else 0

theorem writes_after_resume (s : Stage) (es : List Event) :
    (run s es).writes ≤ (run s es).resumes + pendingWrite s := by
  induction es generalizing s with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have h : write s e + pendingWrite (step s e) ≤ wake s e + pendingWrite s := by
      cases s <;> cases e <;> decide
    have next := ih (step s e)
    simp only [run]
    omega

theorem cancellation (s : Stage) (es : List Event) :
    (run s (.cancel :: es)).resumes = 0 ∧ (run s (.cancel :: es)).writes = 0 := by
  have stopped : ∀ (t : Stage), t = .stopping ∨ t = .closed →
      (run t es).resumes = 0 ∧ (run t es).writes = 0 := by
    induction es with
    | nil => intro t _; simp [run]
    | cons e es ih =>
      intro t ht
      have after : step t e = .stopping ∨ step t e = .closed := by
        rcases ht with rfl | rfl <;> cases e <;> decide
      obtain ⟨noWake, noWrite⟩ := ih (step t e) after
      have before : wake t e = 0 ∧ write t e = 0 := by
        rcases ht with rfl | rfl <;> cases e <;> decide
      simp [run, before.1, before.2, noWake, noWrite]
  have after : step s .cancel = .stopping ∨ step s .cancel = .closed := by cases s <;> decide
  simpa [run, wake, write] using stopped _ after

/-- Completed children stay in the registry until their parent exits.
    The parent closes after all children. A running child needs a safe
    point, so progress to that point is an explicit hypothesis. -/
inductive Owner where
  | accepting | draining | cancelling
  deriving DecidableEq, Repr

structure Scope where
  owner : Owner
  children : List Stage
  deriving Repr

def Scope.done (p : Scope) : Bool :=
  p.owner != .accepting && p.children.all (· == .closed)

def Scope.close (p : Scope) : Scope :=
  {p with owner := if p.owner = .accepting then .draining else p.owner}

def Scope.cancel (p : Scope) : Scope :=
  ⟨.cancelling, p.children.map (fun stage => step stage .cancel)⟩

def Scope.boundary (p : Scope) : Scope :=
  {p with children := p.children.map (fun stage => step stage .checkpoint)}

theorem drain_waits (children : List Stage) :
    (Scope.mk .accepting children).close.done = true ↔ ∀ x ∈ children, x = .closed := by
  simp [Scope.close, Scope.done]

theorem no_orphans (p : Scope) (done : p.done = true) :
    p.owner ≠ .accepting ∧ ∀ x ∈ p.children, x = .closed := by
  simpa [Scope.done] using done

theorem cancel_closes_at_boundary (p : Scope) : p.cancel.boundary.done = true := by
  have h (s : Stage) : step (step s .cancel) .checkpoint = .closed := by cases s <;> rfl
  simp [Scope.cancel, Scope.boundary, Scope.done, List.all_eq_true, h]

end Fresh.TaskLifetime
