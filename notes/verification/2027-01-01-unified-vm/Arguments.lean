import Std

namespace Arguments

variable {α β σ : Type}

/-- The producer has already run, including any effects in the state s.
    The successor receives the surviving prefix and its new argument. -/
def bind (xs : List α) (d : Nat) (v : α) := xs.take d ++ [v]

theorem argument (xs : List α) (d : Nat) (h : d ≤ xs.length) (v : α) :
    (bind xs d v)[d]? = some v := by
  simp [bind, List.length_take, Nat.min_eq_left h]

/-- Both kinds of exit first retain a prefix, then unwind with the result.
    For an ordinary function the current window contributes zero slots. -/
theorem exit (k : σ → List α → α → β) (s : σ) (xs : List α)
    (v : α) (d w : Nat) (h : d ≤ xs.length) (hw : w ≤ d) :
    let ys := bind xs d v
    ys[d]?.map (k s (ys.take w)) = some (k s (xs.take w) v) := by
  have len : (xs.take d).length = d := by simp [Nat.min_eq_left h]
  have keep : (bind xs d v).take w = xs.take w := by
    rw [bind, List.take_append_of_le_length (by rw [len]; exact hw), List.take_take, Nat.min_eq_left hw]
  simp [argument xs d h v, keep]

theorem branch (k : σ → List α → Bool → β) (s : σ) (test : α → Bool)
    (xs : List α) (v : α) (d : Nat) (h : d ≤ xs.length) :
    let ys := bind xs d v
    ys[d]?.map (fun a => k s ys (test a)) = some (k s ys (test v)) := by
  simp [argument xs d h v]

#print axioms argument
#print axioms exit
#print axioms branch

end Arguments
