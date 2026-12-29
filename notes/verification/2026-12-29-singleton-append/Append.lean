import Std

/-! Once the right item has been read, a unique deque may discard
    a hidden prefix before adding that item to its visible contents. -/
namespace PushOne

variable {α : Type}

theorem visible (items : List α) (x : α) (skip : Nat) (h : skip ≤ items.length) :
    (items ++ [x]).drop skip = items.drop skip ++ [x] := by
  rw [List.drop_append_of_le_length h]

theorem shared (items : List α) (x : α) (skip : Nat) :
    ((items.drop skip).concat x, items) = (items.drop skip ++ [x], items) := by
  rw [List.concat_eq_append]

#print axioms visible
#print axioms shared
end PushOne
