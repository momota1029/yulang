import Std

/-!
# Executing a dependency-closed part of a script

A reader points to every provider that can affect its checks, including
implicit dependencies. Roots include all required initializers. Both views
refer to the same original declaration identities. A provider may
appear in both views, even when the reader that needs it is checked late.

Completeness of the dependency relation and stability of the compiler in
a closed view are premises. The results concern acceptance and the order of
the phases. They do not identify a first diagnostic across different orders.
-/
namespace Yulang.UnifiedInference.RunPartition

abbrev View (α : Type) := α → Prop
abbrev Edge (α : Type) := α → α → Prop

variable {α : Type} {e : Edge α} {roots v : View α} {i j : α}

def Closed (e : Edge α) (v : View α) : Prop :=
  ∀ ⦃x y⦄, v x → e x y → v y

inductive Reach (e : Edge α) (roots : View α) : View α where
  | root {x} : roots x → Reach e roots x
  | step {x y} : Reach e roots x → e x y → Reach e roots y

abbrev Now (e : Edge α) (roots : View α) := Reach e roots
abbrev Later (e : Edge α) (roots : View α) := Reach e (fun i => ¬ Now e roots i)

theorem closed (e : Edge α) (roots : View α) : Closed e (Reach e roots) :=
  fun _ _ h edge => h.step edge

theorem least (hv : Closed e v) (start : ∀ x, roots x → v x)
    (h : Reach e roots i) : v i := by
  induction h with
  | root a => exact start _ a
  | step _ edge ih => exact hv ih edge

/-- These are exactly the two obligations on a computed worklist result. -/
theorem worklist_exact (hv : Closed e v) (start : ∀ x, roots x → v x)
    (discovered : ∀ x, v x → Reach e roots x) (i : α) :
    v i ↔ Now e roots i :=
  ⟨discovered i, least hv start⟩

theorem component (hv : Closed e v) (ij : Reach e (· = i) j)
    (ji : Reach e (· = j) i) : v i ↔ v j :=
  ⟨fun h => least (roots := (· = i)) hv (fun _ eq => eq.symm ▸ h) ij,
   fun h => least (roots := (· = j)) hv (fun _ eq => eq.symm ▸ h) ji⟩

/-- Any closed set separating a reader from all roots justifies deferral. -/
theorem outside (hv : Closed e v) (start : ∀ x, roots x → v x) (skip : ¬ v i) :
    ¬ Now e roots i ∧ Later e roots i := by
  have h : ¬ Now e roots i := fun reached => skip (least hv start reached)
  exact ⟨h, .root h⟩

/-- Two readers share provider 0. Requiring reader 1 leaves reader 2 for later. -/
theorem shared_provider :
    let edge : Edge Nat := fun x y => (x = 1 ∨ x = 2) ∧ y = 0
    let root : View Nat := (· = 1)
    Now edge root 0 ∧ Later edge root 0 ∧ ¬ Now edge root 2 ∧ Later edge root 2 := by
  intro edge root
  have c : Closed edge (· ≤ 1) := by
    intro x y _ h
    simp [h.2]
  have skipped := outside (roots := root) (i := 2) c (by simp [root]) (by decide)
  exact ⟨.step (.root rfl) ⟨.inl rfl, rfl⟩, skipped.2.step ⟨.inr rfl, rfl⟩, skipped⟩

theorem covers (e : Edge α) (roots : View α) (i : α) :
    Now e roots i ∨ Later e roots i := by
  by_cases h : Now e roots i
  · exact .inl h
  · exact .inr (.root h)

abbrev All (α : Type) : View α := fun _ => True

def Checks (valid : View α → α → Prop) (v : View α) : Prop :=
  ∀ i, v i → valid v i

/-- Includes any resolution, visibility and specialization information
    that is necessary for the judgment at the original occurrence. -/
def Stable (e : Edge α) (valid : View α → α → Prop) : Prop :=
  ∀ v, Closed e v → ∀ i, v i → (valid v i ↔ valid (All α) i)

variable {valid : View α → α → Prop}

theorem check_cover_iff (stable : Stable e valid) (roots : View α)
    (hv : Closed e v) (cover : ∀ i, Now e roots i ∨ v i) :
    Checks valid (All α) ↔ Checks valid (Now e roots) ∧ Checks valid v := by
  constructor
  · intro ok
    exact ⟨fun x h => (stable _ (closed e roots) x h).mpr (ok x trivial),
           fun x h => (stable _ hv x h).mpr (ok x trivial)⟩
  · rintro ⟨now, later⟩ x _
    rcases cover x with h | h
    · exact (stable _ (closed e roots) x h).mp (now x h)
    · exact (stable _ hv x h).mp (later x h)

theorem check_iff (stable : Stable e valid) (roots : View α) :
    Checks valid (All α) ↔ Checks valid (Now e roots) ∧ Checks valid (Later e roots) :=
  check_cover_iff stable roots (closed _ _) (covers e roots)

/-- The later environment retains providers. A successful check of a
    shared provider can discharge its obligation without checking it twice. -/
theorem reuse_iff (stable : Stable e valid) (ok : Checks valid (Now e roots)) :
    Checks valid (Later e roots) ↔ ∀ i, ¬ Now e roots i → valid (Later e roots) i := by
  refine ⟨fun h x skip => h x (.root skip), fun fresh x late => ?_⟩
  by_cases h : Now e roots x
  · exact (stable _ (closed _ _) x late).mpr ((stable _ (closed _ _) x h).mp (ok x h))
  · exact fresh x h

inductive Outcome (D E V : Type) where
  | compile (diagnostic : D)
  | success (value : V)
  | runtime (error : E)
  | afterRun (diagnostic : D)
  | both (error : E) (diagnostic : D)

variable {S P D E V : Type}

def finish : Except E V → Except D Unit → Outcome D E V
  | .ok v, .ok _ => .success v
  | .error e, .ok _ => .runtime e
  | .ok _, .error d => .afterRun d
  | .error e, .error d => .both e d

/-- State can carry host effects. The last check sees the state left by
    execution on either exit and receives no program to retry. -/
def run (build : S → S × Except D P) (execute : P → S → S × Except E V)
    (check : S → S × Except D Unit) (s : S) : S × Outcome D E V :=
  let (t, prepared) := build s
  match prepared with
  | .error d => (t, .compile d)
  | .ok image =>
    let (u, result) := execute image t
    let (w, diagnostic) := check u
    (w, finish result diagnostic)

inductive Event where | build | execute | check

def record {A : Type} (event : Event) (act : S → S × A)
    (input : List Event × S) : (List Event × S) × A :=
  let (s, a) := act input.2
  ((input.1 ++ [event], s), a)

variable (build : S → S × Except D P) (execute : P → S → S × Except E V)
    (check : S → S × Except D Unit) (s : S)

/-- Instrument the three actual calls, including failures. -/
theorem trace :
    run (record .build build) (fun p => record .execute (execute p))
        (record .check check) ([], s) =
      let (t, result) := run build execute check s
      let log := if (build s).2.isOk then [Event.build, .execute, .check] else [.build]
      ((log, t), result) := by
  simp only [run, record]
  cases build s with
  | mk t prepared => cases prepared <;> rfl

theorem late_failure {t u w : S} {p : P} {r : Except E V} {d : D}
    (ready : build s = (t, .ok p)) (ran : execute p t = (u, r))
    (failed : check u = (w, .error d)) :
    run build execute check s = (w, match r with
      | .ok _ => Outcome.afterRun d
      | .error err => Outcome.both err d) := by
  cases r <;> simp [run, ready, ran, failed, finish]

def Accepted : Outcome D E V → Prop
  | .success _ | .runtime _ => True
  | _ => False

/-- A runtime error alone does not change the source judgment. The
    residual checker must use the same immutable inputs even after I/O. -/
theorem run_iff (stable : Stable e valid) (roots : View α)
    (pre : (build s).2.isOk = true ↔ Checks valid (Now e roots))
    (post : ∀ t p, build s = (t, .ok p) →
      ((check (execute p t).1).2.isOk = true ↔ Checks valid (Later e roots))) :
    Accepted (run build execute check s).2 ↔ Checks valid (All α) := by
  rw [check_iff stable roots, ← pre]
  cases a : build s with
  | mk t prepared =>
    cases prepared with
    | error d => simp [run, a, Accepted, Except.isOk, Except.toBool]
    | ok p =>
      rw [← post t p a]
      cases b : execute p t with
      | mk u result =>
        cases c : check u with
        | mk w diagnostic =>
          cases result <;> cases diagnostic <;> simp [run, a, b, c, finish, Accepted, Except.isOk, Except.toBool]

/-- A cache may omit the intersection only after successful preparation. -/
theorem run_cached_iff (stable : Stable e valid) (roots : View α)
    (pre : (build s).2.isOk = true ↔ Checks valid (Now e roots))
    (post : ∀ t p, build s = (t, .ok p) →
      ((check (execute p t).1).2.isOk = true ↔
        ∀ i, ¬ Now e roots i → valid (Later e roots) i)) :
    Accepted (run build execute check s).2 ↔ Checks valid (All α) := by
  apply run_iff build execute check s stable roots pre
  intro t p ready
  have ok := pre.mp (by rw [ready]; rfl)
  exact (post t p ready).trans (reuse_iff stable ok).symm

end Yulang.UnifiedInference.RunPartition
