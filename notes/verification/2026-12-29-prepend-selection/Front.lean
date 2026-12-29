import Yulang.RegisterCalls

/-! Selection remains in the original order. The initial list is
    copied in reverse and the full private result reversed once. -/
namespace FrontSelection
variable {α : Type}

def push (xs : List α) (value : Option α) :=
  match value with
  | some x => x :: xs
  | none => xs

def write (xs : List α) (value : Option α) :=
  match value with
  | some x => xs ++ [x]
  | none => xs

theorem reversed (xs : List α) (rows : List (Option α)) :
    (rows.foldl write xs.reverse).reverse = rows.foldl push xs := by
  induction rows generalizing xs with
  | nil => simp
  | cons value rest ih =>
    cases value with
    | none => exact ih xs
    | some x =>
      simpa [push, write] using ih (x :: xs)

theorem preserve {β : Type} (f : β → Option α)
    (rows : List β) (initial : List α) :
    ((rows.map f).foldl write initial.reverse).reverse =
    rows.foldl (fun acc i => push acc (f i)) initial := by
  rw [reversed, List.foldl_map]

#print axioms reversed
#print axioms preserve
end FrontSelection
