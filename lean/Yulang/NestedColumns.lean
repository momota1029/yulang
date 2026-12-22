import Std

/-!
A list-valued field has one length per parent row followed by the
concatenated children. A window in a parent column selects a contiguous
window in each child. Reapply this step for every intervening list,
including levels whose selected rows have no children. A product
reuses the incoming window for each field independently.
-/
namespace Yulang.NestedColumns

variable {α : Type}

def window (start count : Nat) (xs : List α) : List α :=
  (xs.drop start).take count

def sizes (rows : List (List α)) : List Nat := rows.map List.length

-- A half-open interval can be advanced through lengths without
-- examining any scalar payload.
def descend (lengths : List Nat) (start count : Nat) : Nat × Nat :=
  ((lengths.take start).sum, (window start count lengths).sum)

theorem middle (xs ys zs : List α) :
    window xs.length ys.length (xs ++ ys ++ zs) = ys := by
  simp only [window, List.append_assoc, List.drop_left, List.take_left]

theorem width (rows : List (List α)) : (sizes rows).sum = rows.flatten.length := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => simp [sizes] at ih ⊢

theorem boundaries (xs ys zs : List (List α)) :
    descend (sizes (xs ++ ys ++ zs)) xs.length ys.length =
      (xs.flatten.length, ys.flatten.length) := by
  rw [← width, ← width]
  have hx : (sizes xs).length = xs.length := List.length_map _
  have hy : (sizes ys).length = ys.length := List.length_map _
  have h : sizes (xs ++ ys ++ zs) = sizes xs ++ sizes ys ++ sizes zs := by
    simp [sizes]
  rw [h, ← hx, ← hy]
  simp only [descend, List.append_assoc, List.take_left, window, List.drop_left]

theorem segment (xs ys zs : List (List α)) :
    let span := descend (sizes (xs ++ ys ++ zs)) xs.length ys.length
    window span.1 span.2 (xs ++ ys ++ zs).flatten = ys.flatten := by
  dsimp only
  rw [boundaries, List.flatten_append, List.flatten_append]
  exact middle _ _ _

theorem nested (xs ys zs : List (List (List α))) :
    let all := xs ++ ys ++ zs
    let outer := descend (sizes all) xs.length ys.length
    let inner := descend (sizes all.flatten) outer.1 outer.2
    window inner.1 inner.2 all.flatten.flatten = ys.flatten.flatten := by
  dsimp only
  rw [boundaries, List.flatten_append, List.flatten_append]
  exact segment _ _ _

-- Replace the whole selected segment before publishing new lengths.
-- This need not preserve the size of the inner list.
def splice (start count : Nat) (new data : List α) : List α :=
  data.take start ++ new ++ data.drop (start + count)

theorem replace (xs ys zs : List (List α)) (new : List α) :
    let span := descend (sizes (xs ++ ys ++ zs)) xs.length ys.length
    splice span.1 span.2 new (xs ++ ys ++ zs).flatten = xs.flatten ++ new ++ zs.flatten := by
  dsimp only
  rw [boundaries, List.flatten_append, List.flatten_append]
  simp only [splice, ← List.length_append, List.drop_left]
  rw [List.append_assoc xs.flatten ys.flatten, List.take_left]

end Yulang.NestedColumns
