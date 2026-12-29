import Std

/- An ordered cursor decision emits the head whose index it advances.
   No order law, stability assumption or key distinctness is required. -/
namespace Words

variable {α : Type}
def consume (left : α → α → Bool) : Nat → List α → List α → List α → List α
  | 0, a, b, out => out ++ a ++ b
  | _ + 1, [], b, out => out ++ b
  | _ + 1, a, [], out => out ++ a
  | k + 1, x :: xs, y :: ys, out =>
      if left x y then consume left k xs (y :: ys) (out ++ [x])
      else consume left k (x :: xs) ys (out ++ [y])

/- The interpreter may either stop with the suffix or drain one head at
   a time. Its return on the empty pair is the current output. -/
theorem drain (ordinary : List α → List α → List α)
    (done : ∀ out, ordinary [] out = out)
    (one : ∀ x xs out, ordinary (x :: xs) out = out ++ x :: xs ∨
        ordinary (x :: xs) out = ordinary xs (out ++ [x]))
    (xs out : List α) : ordinary xs out = out ++ xs := by
  induction xs generalizing out with
  | nil => simp [done]
  | cons x xs ih =>
    rcases one x xs out with h | h
    · exact h
    · simp [h, ih]

theorem agrees (left : α → α → Bool) (ordinary : List α → List α → List α → List α)
    (emptyA : ∀ b out, ordinary [] b out = out ++ b)
    (emptyB : ∀ a out, ordinary a [] out = out ++ a)
    (step : ∀ x xs y ys out, ordinary (x :: xs) (y :: ys) out =
      if left x y then ordinary xs (y :: ys) (out ++ [x])
      else ordinary (x :: xs) ys (out ++ [y]))
    (k : Nat) (a b out : List α) (enough : a.length + b.length ≤ k) :
    ordinary a b out = consume left k a b out := by
  induction k generalizing a b out with
  | zero =>
    have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst a
    simp [consume, emptyA]
  | succ k ih =>
    cases a with
    | nil => simp [consume, emptyA]
    | cons x xs =>
      cases b with
      | nil => simp [consume, emptyB]
      | cons y ys =>
        rw [step, consume]
        simp only [List.length_cons] at enough
        split
        · exact ih _ _ _ (by simp only [List.length_cons]; omega)
        · exact ih _ _ _ (by simp only [List.length_cons]; omega)

#print axioms drain
#print axioms agrees
end Words
