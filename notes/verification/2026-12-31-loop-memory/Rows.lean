import Std

/-!
Reconstruct the argument rows of a fixed-width inner traversal. At each
invocation the guard must establish the same count and width for the visible
rows, and check their element type before passing any words to the traversal.
-/
namespace Yulang.LoopMemory

def splitRows (width : Nat) : Nat → List Int64 → List (List Int64)
  | 0, _ => []
  | n+1, xs => xs.take width :: splitRows width n (xs.drop width)

theorem unpack (w : Nat) (rows : List (List Int64))
    (width : ∀ r ∈ rows, r.length = w) :
    splitRows w rows.length rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have h := width row (by simp)
    have tail : ∀ r ∈ rows, r.length = w := fun r hr => width r (by simp [hr])
    have t : (row ++ rows.flatten).take w = row := by rw [← h, List.take_left]
    have d : (row ++ rows.flatten).drop w = rows.flatten := by rw [← h, List.drop_left]
    rw [List.length_cons, List.flatten_cons, splitRows, t, d, ih tail]

theorem rebind {α : Type} (step : α → List Int64 → α) (seed : α)
    (w n : Nat) (xs : List (List Int64)) (count : xs.length = n)
    (width : ∀ r ∈ xs, r.length = w) :
    (splitRows w n xs.flatten).foldl step seed = xs.foldl step seed := by
  rw [← count, unpack w xs width]

#print axioms unpack
#print axioms rebind

end Yulang.LoopMemory
