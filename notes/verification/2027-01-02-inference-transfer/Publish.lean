import Std

/-!
The lists high and low are each already in publication order (descending
indices). A worker can compute low privately before high finishes. Only the
ordered prefix before the first error is published. Each answer depends
on its job and the read view given to it. This model assumes deterministic
views, answers and publications and no other effects.
-/
namespace Yuami.Publish

variable {S J R V E : Type}

structure Solver (S J R V E : Type) where
  read : S → J → R
  solve : J → R → Except E V
  put : S → J → V → S

structure Result (S J V E : Type) where
  state : S
  outputs : List (J × V)
  failure : Option (J × E)

def Result.prepend (j : J) (v : V) (r : Result S J V E) : Result S J V E :=
  { r with outputs := (j, v) :: r.outputs }

variable (d : Solver S J R V E)

def serial (s : S) : List J → Result S J V E
  | [] => ⟨s, [], none⟩
  | j :: js =>
    match d.solve j (d.read s j) with
    | .error e => ⟨s, [], some (j, e)⟩
    | .ok v => (serial (d.put s j v) js).prepend j v

def prepare (p : S) : List J → List (J × Except E V)
  | [] => []
  | j :: js =>
    match d.solve j (d.read p j) with
    | .error e => [(j, .error e)]
    | .ok v => (j, .ok v) :: prepare (d.put p j v) js

def commit (s : S) : List (J × Except E V) → Result S J V E
  | [] => ⟨s, [], none⟩
  | (j, .error e) :: _ => ⟨s, [], some (j, e)⟩
  | (j, .ok v) :: rest => (commit (d.put s j v) rest).prepend j v

def split (s p : S) (high low : List J) :=
  commit d s (prepare d s high ++ prepare d p low)

/-- Agreement is required only at the next read. After a successful
publication the invariant can change with the remaining list. -/
structure Stable (inv : S → S → List J → Prop) : Prop where
  same : ∀ p s j js, inv p s (j :: js) → d.read p j = d.read s j
  step : ∀ p s j js v, inv p s (j :: js) → d.solve j (d.read s j) = .ok v →
    inv (d.put p j v) (d.put s j v) js

variable {d} {inv : S → S → List J → Prop}

theorem replay (stable : Stable d inv) {p s : S} {jobs : List J}
    (start : inv p s jobs) :
    commit d s (prepare d p jobs) = serial d s jobs := by
  induction jobs generalizing s p with
  | nil => rfl
  | cons j js ih =>
    rw [serial, prepare, stable.same _ _ _ _ start]
    cases ans : d.solve j (d.read s j) with
    | error => rfl
    | ok v =>
      exact congrArg (Result.prepend j v) (ih (stable.step _ _ _ _ _ start ans))

/-- Only a successful high prefix needs to agree with the private
environment at the boundary. Otherwise its failure wins unconditionally. -/
theorem split_eq (stable : Stable d inv) {s p : S} {high low : List J}
    (start : (serial d s high).failure = none → inv p (serial d s high).state low) :
    split d s p high low = serial d s (high ++ low) := by
  induction high generalizing s with
  | nil => exact replay stable (start rfl)
  | cons j js ih =>
    unfold split
    rw [List.cons_append, serial, prepare]
    rw [serial] at start
    cases ans : d.solve j (d.read s j) with
    | error => rfl
    | ok v =>
      rw [ans] at start
      exact congrArg (Result.prepend j v) (ih (s := d.put s j v) start)

private def reader : Solver Bool Bool Bool Unit Unit where
  read s _ := s
  solve j seen := if j && !seen then .error () else .ok ()
  put _ _ _ := true

/-- Job true requires the publication from job false. The private
reader still sees the initial state and reports a spurious failure. -/
theorem stale :
    (serial reader false [false, true]).failure = none ∧
    (split reader false false [false] [true]).failure = some (true, ()) :=
  ⟨rfl, rfl⟩

#print axioms replay
#print axioms split_eq
#print axioms stale
end Yuami.Publish
