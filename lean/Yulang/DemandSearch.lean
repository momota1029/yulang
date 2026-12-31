import Std

/-!
# Residual choices and their certificates

A successful path returns a result and consumes the entire certificate.
The branching set need not be finite. In particular this construction
does not enumerate a universe of types. Bind continues each alternative
separately, preserving correlations between all uses along that path.
-/

namespace Yulang.Demand

inductive Search (I A : Type) where
  | fail
  | ok (x : A)
  | step (next : I → Search I A)

namespace Search

variable {I A B : Type}

def bind : Search I A → (A → Search I B) → Search I B
  | .fail, _ => .fail
  | .ok x, k => k x
  | .step next, k => .step fun i => (next i).bind k

def accept : Search I A → (A → Prop) → Prop
  | .fail, _ => False
  | .ok x, R => R x
  | .step next, R => ∃ i, (next i).accept R

def run : Search I A → List I → Option A
  | .ok x, [] => some x
  | .step next, i :: rest => (next i).run rest
  | _, _ => none

@[simp] theorem accept_bind (p : Search I A) (k : A → Search I B) (R : B → Prop) :
    (p.bind k).accept R ↔ p.accept fun x => (k x).accept R := by
  induction p <;> simp_all only [bind, accept]

theorem accept_iff_run (p : Search I A) (R : A → Prop) :
    p.accept R ↔ ∃ tape x, p.run tape = some x ∧ R x := by
  induction p with
  | fail =>
    constructor
    · simp [accept]
    · rintro ⟨_ | ⟨_, _⟩, x, h, _⟩ <;> cases h
  | ok x =>
    constructor
    · exact fun h => ⟨[], x, rfl, h⟩
    · rintro ⟨_ | ⟨_, _⟩, y, h, hy⟩ <;> cases h
      exact hy
  | step next ih =>
    simp only [accept, ih]
    constructor
    · rintro ⟨i, rest, x, h, hx⟩
      exact ⟨i :: rest, x, h, hx⟩
    · rintro ⟨_ | ⟨i, rest⟩, x, h, hx⟩
      · cases h
      · exact ⟨i, rest, x, h, hx⟩

theorem accept_iff (p : Search I A) (R : A → Prop) :
    p.accept R ↔ ∃ x, p.accept (· = x) ∧ R x := by
  simp only [accept_iff_run]
  constructor
  · rintro ⟨t, x, h, hx⟩
    exact ⟨x, ⟨t, x, h, rfl⟩, hx⟩
  · rintro ⟨x, ⟨t, _, h, rfl⟩, hx⟩
    exact ⟨t, _, h, hx⟩

end Search
end Yulang.Demand
