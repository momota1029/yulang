import Std

/-!
# Sharing the decision syntax of a case or an inline handler

The read phase is fixed within a declaration environment. Interpretation
is dynamic, including argument checks, row permissions, diagnostics, and
allocation of fresh delimiters. A cached branch is not a delimiter.
-/
namespace Yulang.UnifiedInference.PreparedArms

variable {K P E S : Type} [DecidableEq K]

abbrev Table (K P : Type) := K → Option P

def Sound (read : K → Except E P) (t : Table K P) : Prop :=
  ∀ k p, t k = some p → read k = .ok p

def fetch (read : K → Except E P) (t : Table K P) (k : K) : Except E P :=
  match t k with
  | some p => .ok p
  | none => read k

def remember (t : Table K P) (k : K) (p : P) : Table K P :=
  fun j => if j = k then some p else t j

omit [DecidableEq K] in
theorem fetch_eq {read : K → Except E P} {t : Table K P} (h : Sound read t) (k : K) :
    fetch read t k = read k := by
  unfold fetch
  split
  · exact (h _ _ ‹_›).symm
  · rfl

theorem extend {read : K → Except E P} {t : Table K P} (h : Sound read t)
    {k : K} {p : P} (ok : read k = .ok p) : Sound read (remember t k p) := by
  intro j q eq
  by_cases e : j = k
  · subst j
    simp [remember] at eq
    exact eq ▸ ok
  · exact h _ _ (by simpa [remember, e] using eq)

-- A dynamic action can fail, inspect all enclosing delimiters or keep
-- this one live while the next action enters exactly the same site.
abbrev Enter (K P E S : Type) := K → Nat → P → S → Except E S

def run (read : K → Except E P) (enter : Enter K P E S) (n : Nat) (s : S) :
    List K → Except E S
  | [] => .ok s
  | k :: ks => match read k with
    | .error e => .error e
    | .ok p => match enter k n p s with
      | .error e => .error e
      | .ok s' => run read enter (n+1) s' ks

def reuse (read : K → Except E P) (enter : Enter K P E S) (t : Table K P) (n : Nat) (s : S) :
    List K → Except E S
  | [] => .ok s
  | k :: ks => match fetch read t k with
    | .error e => .error e
    | .ok p => match enter k n p s with
      | .error e => .error e
      | .ok s' => reuse read enter (remember t k p) (n+1) s' ks

theorem trace {read : K → Except E P} (enter : Enter K P E S)
    {t : Table K P} (h : Sound read t) (n : Nat) (s : S) (ks : List K) :
    reuse read enter t n s ks = run read enter n s ks := by
  induction ks generalizing n s t with
  | nil => rfl
  | cons k ks ih =>
    rw [reuse, run, fetch_eq h]
    cases ok : read k with
    | error => rfl
    | ok p =>
      dsimp only
      cases enter k n p s with
      | error => rfl
      | ok s' => exact ih (extend h ok) (n+1) s'

theorem initial (read : K → Except E P) (enter : Enter K P E S)
    (n : Nat) (s : S) (ks : List K) :
    reuse read enter (fun _ => none) n s ks = run read enter n s ks :=
  trace enter (by intro k p h; contradiction) n s ks

-- Delimiter identity is observed even if both reads return the same plan.
theorem distinct (n i j : Nat) (lt : i < j) : n + i ≠ n + j := by omega

def misses (key : K) (seen : Bool) : List K → Nat
  | [] => 0
  | k :: ks => if k = key then (if seen then 0 else 1) + misses key true ks
               else misses key seen ks

theorem once (key : K) (ks : List K) (seen : Bool) :
    misses key seen ks = if seen = false ∧ key ∈ ks then 1 else 0 := by
  induction ks generalizing seen with
  | nil => simp [misses]
  | cons k ks ih =>
    by_cases eq : k = key
    · subst k
      cases seen <;> simp [misses, ih]
    · simp [misses, ih, eq, Ne.symm eq]

end Yulang.UnifiedInference.PreparedArms
