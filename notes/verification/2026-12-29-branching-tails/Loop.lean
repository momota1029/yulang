import Std

/- A step runs a tree of guards and expressions. It either returns an answer,
transfers to the next immutable tuple of parameters, or declines the *whole*
step. The premise specifies all accepted paths, including different arms of
the same branch. A declined path need not agree on intermediate temporaries. -/
namespace BranchingTails
variable {S R : Type}

def chunk (step : S → Option (R ⊕ S)) : Nat → S → R ⊕ S
  | 0, s => .inr s
  | n+1, s =>
    match step s with
    | none => .inr s
    | some (.inl x) => .inl x
    | some (.inr t) => chunk step n t

variable (step : S → Option (R ⊕ S)) (run : S → R)

def finish : R ⊕ S → R := Sum.elim id run

theorem resume
    (accepted : ∀ s out, step s = some out → finish run out = run s)
    (fuel : Nat) (s : S) :
    finish run (chunk step fuel s) = run s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [chunk]
    cases h : step s with
    | none => rfl
    | some out =>
      refine Eq.trans ?_ (accepted s out h)
      cases out with
      | inl x => rfl
      | inr t => exact ih t

theorem declined (n : Nat) (s : S) (miss : step s = none) :
    chunk step (n+1) s = .inr s := by simp [chunk, miss]

#print axioms resume
#print axioms declined
end BranchingTails
