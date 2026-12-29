import Std

namespace Split
variable {α : Type}

/-- Starting at a valid header, the loop returns the accumulator
    and the untouched suffix. Allow either orientation at return. -/
def walk : Nat → List α → List α → List α × List α
  | 0, xs, ys => (ys, xs)
  | _+1, [], ys => (ys, [])
  | n+1, x :: xs, ys => walk n xs (ys ++ [x])

theorem split (n : Nat) (xs ys : List α) :
    walk n xs ys = (ys ++ xs.take n, xs.drop n) := by
  induction n generalizing xs ys with
  | zero => simp [walk]
  | succ n ih =>
    cases xs with
    | nil => simp [walk]
    | cons x xs => simp [walk, ih, List.append_assoc]

theorem views (n : Nat) (xs : List α) :
    let k := min n xs.length
    walk n xs [] = (xs.take k, xs.drop k) := by
  dsimp
  rw [split, List.nil_append]
  rcases Nat.le_total n xs.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_of_length_le h, List.drop_eq_nil_of_le h]
    simp

theorem orientation (n : Nat) (xs : List α) :
    (walk n xs []).swap = (xs.drop n, xs.take n) := by
  simp [split]

theorem preserves (n : Nat) (xs : List α) :
    (walk n xs []).1 ++ (walk n xs []).2 = xs := by
  simp [split]

#print axioms split
#print axioms views
#print axioms orientation
#print axioms preserves
end Split
