import Std

namespace EmptyList

inductive Buffer (α : Type) where
  | empty
  | owned (xs : List α)

variable {α : Type}

def view : Buffer α → List α
  | .empty => []
  | .owned xs => xs

def push : Buffer α → α → Buffer α
  | .empty, x => .owned [x]
  | .owned xs, x => .owned (xs ++ [x])

theorem read (f : List α → β) :
    f (view .empty) = f (view (.owned [])) := rfl

theorem write (b : Buffer α) (x : α) :
    view (push b x) = view b ++ [x] := by
  cases b <;> rfl

theorem append (b : Buffer α) (xs : List α) :
    view (xs.foldl push b) = view b ++ xs := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, write, List.append_assoc]

theorem resumes (b : Buffer α) (left right : List α) :
    (view (left.foldl push b), view (right.foldl push b), view b) =
      (view b ++ left, view b ++ right, view b) := by
  rw [append, append]

#print axioms read
#print axioms write
#print axioms append
#print axioms resumes
end EmptyList
