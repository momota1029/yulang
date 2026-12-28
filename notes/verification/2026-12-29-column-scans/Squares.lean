/-! A stream of self-products. The operations include their own rounding.
    The state may contain a high term and its correction. -/
namespace ColumnSquares
variable {α State : Type} (mul : α → α → α) (step : State → α → State)

def old (xs : List α) (initial : State) : State :=
  (xs.map fun x => mul x x).foldl step initial

def streamed (xs : List α) (initial : State) : State :=
  (xs.zip xs).foldl (fun s p => step s (mul p.1 p.2)) initial

theorem same_order (xs : List α) (initial : State) :
    streamed mul step xs initial = old mul step xs initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    exact ih (step initial (mul x x))

theorem same_check (valid : α → Bool) (xs : List α)
    (bounded : ∀ x ∈ xs, valid (mul x x) = valid x) :
    (xs.map fun x => mul x x).all valid = xs.all valid := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.all_cons, List.all_cons, bounded x (by simp)]
    rw [ih (by intro y h; exact bounded y (by simp [h]))]

theorem projection (valid : α → Bool) (xs : List α) (initial : State)
    (bounded : ∀ x ∈ xs, valid (mul x x) = valid x) :
    (if (xs.map fun x => mul x x).all valid then some (xs, old mul step xs initial)
      else none).map Prod.fst =
    (if xs.all valid then some xs else none) := by
  rw [same_check mul valid xs bounded]
  split <;> rfl

#print axioms same_order
#print axioms same_check
#print axioms projection
end ColumnSquares
