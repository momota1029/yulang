import Std

/-!
A cut has a fixed group, order and inference program. All observations
that can affect its answer are explicit reads. Each key denotes the same
query across runs. Payloads and answers use exact, portable identities,
including any plans or diagnostics. An origin identifies a binding
instance, including its evaluation, across the entire run. Establishing
such identities and complete observations in Rust is outside this model.
-/
namespace Yuami.Replay

structure Slot where
  origin : Nat
  port : Nat
  row : Bool
  deriving DecidableEq

-- A missing cell, an ordinary payload or a payload with a captured slot.
abbrev Cell (V : Type) := Option (Option Slot × V)
abbrev View (V : Type) := Nat → Cell V
abbrev Log (V : Type) := List (Nat × Cell V)

inductive Job (V A : Type) where
  | done (answer : A)
  | ask (key : Nat) (next : Cell V → Job V A)

variable {V A S E : Type}

def run (env : View V) : Job V A → Log V × A
  | .done a => ([], a)
  | .ask k next =>
    let rest := run env (next (env k))
    ((k, env k) :: rest.1, rest.2)

variable [DecidableEq V]

def valid (env : View V) : Log V → Bool
  | [] => true
  | (k, x) :: rest => if env k = x then valid env rest else false

theorem agrees {env : View V} {log : Log V} {k : Nat} {x : Cell V}
    (ok : valid env log = true) (seen : (k, x) ∈ log) : env k = x := by
  induction log with
  | nil => cases seen
  | cons entry rest ih =>
    rcases entry with ⟨i, y⟩
    rw [valid] at ok
    split at ok
    · cases seen with
      | head => assumption
      | tail _ later => exact ih ok later
    · contradiction

def slot (x : Cell V) := x.bind Prod.fst

/-- Both sharing and separation are preserved for captured cells. -/
theorem sharing {env : View V} {log : Log V} {i j : Nat} {p q : Slot} {x y : V}
    (ok : valid env log = true)
    (left : (i, some (some p, x)) ∈ log) (right : (j, some (some q, y)) ∈ log) :
    slot (env i) = slot (env j) ↔ p = q := by
  rw [agrees ok left, agrees ok right]
  exact ⟨Option.some.inj, congrArg some⟩

/-- Checking the old path suffices even if prior answers select later queries. -/
theorem replay {old env : View V} {job : Job V A}
    (ok : valid env (run old job).1 = true) : run env job = run old job := by
  induction job with
  | done => rfl
  | ask k next ih =>
    change valid env ((k, old k) :: (run old (next (old k))).1) = true at ok
    rw [valid] at ok
    split at ok
    · next same => rw [run, run, same, ih _ ok]
    · contradiction

structure Saved (job : Job V A) where
  old : View V
  log : Log V
  answer : A
  exactRun : run old job = (log, answer)

def infer (env : View V) (job : Job V A) (saved : Option (Saved job)) : A :=
  match saved with
  | some s => if valid env s.log then s.answer else (run env job).2
  | none => (run env job).2

theorem fallback (env : View V) (job : Job V A) (saved : Option (Saved job)) :
    infer env job saved = (run env job).2 := by
  cases saved with
  | none => rfl
  | some s =>
    rw [infer]
    split
    · next ok =>
      have h : valid env (run s.old job).1 = true := by
        rw [s.exactRun]
        exact ok
      rw [replay h, s.exactRun]
    · rfl

structure Cut (S E V A : Type) where
  init : S → List E × S
  view : S → View V
  job : Job V A
  saved : Option (Saved job)
  publish : S → A → S

/-- Validation occurs after each initializer. A miss reruns only inference. -/
def execute (useCache : Bool) (s : S) : List (Cut S E V A) → List E × S
  | [] => ([], s)
  | c :: cs =>
    let (events, t) := c.init s
    let answer := infer (c.view t) c.job (if useCache then c.saved else none)
    let rest := execute useCache (c.publish t answer) cs
    (events ++ rest.1, rest.2)

theorem ordered (s : S) (cs : List (Cut S E V A)) :
    execute true s cs = execute false s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [execute, execute]
    cases c.init s with
    | mk events t =>
      dsimp only
      rw [fallback, fallback, ih]

/-- Same port and payload, different binding. A newly filled cell
also invalidates a previous observation of absence. -/
theorem invalidated :
    let current : View Unit := fun _ => some (some ⟨1, 0, false⟩, ())
    valid current [(0, some (some ⟨0, 0, false⟩, ()))] = false ∧
    valid current [(0, none)] = false :=
  ⟨rfl, rfl⟩

#print axioms agrees
#print axioms sharing
#print axioms replay
#print axioms fallback
#print axioms ordered
#print axioms invalidated
end Yuami.Replay
