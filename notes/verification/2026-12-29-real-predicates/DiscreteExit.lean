import Yulang.RegisterCalls

/-! Project away only NaN payloads. The operation and branch laws
are hypotheses. There is no projection on the final discrete result. -/
namespace DiscreteExit
variable {A B C : Type}

-- B carries observable state, including integers and branch results.
-- A carries the private words for arithmetic, C the discrete result.
def run (step : A → B → C ⊕ A × B) : Nat → A → B → Option C
  | 0, _, _ => none
  | n+1, a, b => match step a b with
    | .inl c => some c
    | .inr (x,y) => run step n x y

def project (p : A → A) (v : C ⊕ A × B) := v.map id (Prod.map p id)

theorem same (p : A → A) (op : A → B → C ⊕ A × B)
    (law : ∀ a b, project p (op (p a) b) = project p (op a b))
    (n : Nat) (a : A) (b : B) :
    run (fun x y => project p (op x y)) n (p a) b = run op n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [run, run, law]
    cases h : op a b with
    | inl => rfl
    | inr r =>
      obtain ⟨x,y⟩ := r
      exact ih x y

#print axioms same
end DiscreteExit
