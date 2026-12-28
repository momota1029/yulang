import Yulang.RegisterCalls

/-! Two updates per row, with arithmetic in source order. -/
namespace OrderedRows
variable {α β : Type}

-- Regard each operation as an update whose first parameter is
-- always the running value, whether used on its left or right.
def row (a b : α → β → α) (s : α) (xy : β × β) := b (a s xy.1) xy.2

theorem pair (a b : α → β → α) (s : α) (rows : List (β × β)) :
    rows.foldl (row a b) s =
    (rows.flatMap fun xy => [(a, xy.1), (b, xy.2)]).foldl
      (fun t u => u.1 t u.2) s := by
  induction rows generalizing s with
  | nil => rfl
  | cons xy tail ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    exact ih _

-- If normalization can be delayed separately for both operations,
-- normalizing just the final exposed result gives the same value.
theorem exposed (c : α → α) (a b : α → β → α)
    (left : ∀ x y, c (a (c x) y) = c (a x y))
    (right : ∀ x y, c (b (c x) y) = c (b x y))
    (s : α) (rows : List (β × β)) :
    rows.foldl (row (fun x y => c (a x y)) (fun x y => c (b x y))) (c s) =
      c (rows.foldl (row a b) s) := by
  induction rows generalizing s with
  | nil => rfl
  | cons xy tail ih =>
    simp only [List.foldl_cons, row, left, right]
    exact ih _

#print axioms pair
#print axioms exposed
end OrderedRows
