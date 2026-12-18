import Std

/-! Executable Yumark before named-field packing and optional-domain
    resolution. A document operand is already a suspended quotation. -/
namespace Yulang.CommandArguments

inductive Part (α : Type) where
  | parens (args : List α)
  | document (d : α)

variable {α : Type} (unit : α)

def operands : Part α → List α
  | .parens [] => [unit]
  | .parens (a :: rest) => a :: rest
  | .document d => [d]

def flush : List α → List (List α)
  | [] => []
  | a :: rest => [a :: rest]

/-- Nonempty parentheses start a group that can take trailing documents.
    Empty parentheses finish their own call immediately. -/
def groups (pending : List α) : List (Part α) → List (List α)
  | [] => flush pending
  | .parens [] :: rest => flush pending ++ [unit] :: groups [] rest
  | .parens (a :: args) :: rest => flush pending ++ groups (a :: args) rest
  | .document d :: rest => groups (pending ++ [d]) rest

theorem order (pending : List α) (xs : List (Part α)) :
    (groups unit pending xs).flatten = pending ++ xs.flatMap (operands unit) := by
  have done (ys : List α) : (flush ys).flatten = ys := by cases ys <;> simp [flush]
  induction xs generalizing pending with
  | nil => simp [groups, done]
  | cons x xs ih =>
    cases x with
    | parens args => cases args <;> simp [groups, operands, done, ih]
    | document d => simp [groups, operands, ih]

theorem unit_boundary (xs : List (Part α)) :
    groups unit [] (.parens [] :: xs) = [unit] :: groups unit [] xs := rfl

end Yulang.CommandArguments
