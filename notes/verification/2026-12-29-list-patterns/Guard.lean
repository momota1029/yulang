import Std

namespace PatternList

variable {α R : Type}

def emptyFirst (xs : List α) (empty : R) (next : α → List α → R) (miss : R) : R :=
  if xs.length = 0 then empty else
  if xs.length > 0 then
    match xs with
    | [] => miss
    | x :: tail => next x tail
  else miss

theorem combine (xs : List α) (empty : R) (next : α → List α → R) (miss : R) :
    emptyFirst xs empty next miss =
      match xs with
      | [] => empty
      | x :: tail => next x tail := by
  cases xs <;> simp [emptyFirst]

theorem view (xs : List α) (skip : Nat) (head : α) (rest : List α)
    (h : xs.drop skip = head :: rest) :
    xs[skip]? = some head ∧ xs.drop (skip + 1) = rest := by
  constructor
  · simpa using congrArg List.head? h
  · rw [← List.drop_drop, h]
    rfl

theorem spread (n k : Nat) :
    (n : Int) > (k : Int) - 1 ↔ k ≤ n := by omega

#print axioms combine
#print axioms view
#print axioms spread
end PatternList
