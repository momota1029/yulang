import Std

/-!
# Syntax observations in one fixed operand chain

A successful observation is an expression node or an ordered list of
optionally named nodes with its named_end boundary. The proof is generic
in this payload P and the syntax error E. Only the observer is fixed.
-/
namespace Yulang.UnifiedInference.ArgumentSites

variable {n : Nat} {P E A : Type}

abbrev Table (n : Nat) (P : Type) := Fin n → Option P

variable (read : Fin n → Except E P)

def Valid (t : Table n P) := ∀ i p, t i = some p → read i = .ok p

theorem empty : Valid read (fun _ => none) := by
  intro i p h
  cases h

def lookup (t : Table n P) (i : Fin n) : Except E P × Table n P :=
  match t i with
  | some p => (.ok p, t)
  | none =>
    match read i with
    | .error e => (.error e, t)
    | .ok p => (.ok p, fun j => if j = i then some p else t j)

theorem lookup_exact {t : Table n P} (ok : Valid read t) (i : Fin n) :
    (lookup read t i).1 = read i ∧ Valid read (lookup read t i).2 ∧
    ∀ j, (lookup read t i).2 j = if j = i then (read j).toOption else t j := by
  cases h : t i with
  | some p =>
    refine ⟨by simp [lookup, h, ok i p h], by simpa [lookup, h] using ok, ?_⟩
    intro j
    by_cases e : j = i <;> simp [lookup, h, e, ok i p h, Except.toOption]
  | none =>
    cases r : read i with
    | error e =>
      refine ⟨by simp [lookup, h, r], by simpa [lookup, h, r] using ok, ?_⟩
      intro j
      by_cases e : j = i <;> simp [lookup, h, r, e, Except.toOption]
    | ok p =>
      simp only [lookup, h, r, true_and]
      constructor
      · intro j q eq
        by_cases e : j = i
        · subst j
          simp at eq
          exact eq ▸ r
        · exact ok _ _ (by simpa [e] using eq)
      · intro j
        by_cases e : j = i <;> simp [e, r, Except.toOption]

/-- A continuation carries its current environment. After every answer,
including hits and errors, it can change state, revisit any position,
or stop without querying the rest. A includes the final caller state. -/
inductive Trace (n : Nat) (E P A : Type) where
  | done (result : A)
  | ask (i : Fin n) (next : Except E P → Trace n E P A)

def Trace.direct : Trace n E P A → A × List (Fin n)
  | .done a => (a, [])
  | .ask i next =>
    let out := (next (read i)).direct
    (out.1, i :: out.2)

def Trace.run : Trace n E P A → Table n P → A × Table n P
  | .done a, t => (a, t)
  | .ask i next, t =>
    let answer := lookup read t i
    (next answer.1).run answer.2

/-- Exactly the successful observations on the actual path are saved.
Entries outside this path retain their original values. -/
theorem Trace.refines (q : Trace n E P A) {t : Table n P} (ok : Valid read t) :
    (q.run read t).1 = (q.direct read).1 ∧ Valid read (q.run read t).2 ∧
    ∀ j, (q.run read t).2 j =
      if j ∈ (q.direct read).2 then (read j).toOption else t j := by
  induction q generalizing t with
  | done => simp [run, direct, ok]
  | ask i next ih =>
    obtain ⟨answer, valid, record⟩ := lookup_exact read ok i
    obtain ⟨same, final, entries⟩ := ih (read i) valid
    simp only [run, direct, answer]
    refine ⟨same, final, fun j => ?_⟩
    rw [entries, record]
    by_cases e : j = i <;> simp [e]

end Yulang.UnifiedInference.ArgumentSites
