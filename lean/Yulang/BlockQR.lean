import Std

/-! Streaming QR. Interpret a row by its entries on the columns in
    use. The bounds and physical layout are checked separately. The
    rotation may include rounding, signed zero, or exceptional values. -/
namespace Yulang.BlockQR

variable {A : Type}
abbrev Row (A : Type) := Nat → A
abbrev Turn (A : Type) := A → A → A → A → A × A

-- The first two arguments are the pivot entries, the next two
-- are the entries in one column. Both results use the old values.
def mix (turn : Turn A) (i : Nat) (x y : Row A) (j : Nat) :=
  turn (x i) (y i) (x j) (y j)

def insert (turn : Turn A) (i : Nat) : List (Row A) → Row A → List (Row A)
  | [], _ => []
  | x :: xs, y =>
    let pair := mix turn i x y
    (fun j => (pair j).1) :: insert turn (i+1) xs (fun j => (pair j).2)

def cut (z : A) (i : Nat) (x : Row A) : Row A :=
  fun j => if i ≤ j then x j else z

def upper (z : A) (i : Nat) : List (Row A) → List (Row A)
  | [] => []
  | x :: xs => cut z i x :: upper z (i+1) xs

-- Only evaluate the live suffix of the pivot row. The incoming row
-- buffer need not be updated at or to the left of the pivot.
def update (turn : Turn A) (z : A) (i : Nat) : List (Row A) → Row A → List (Row A)
  | [], _ => []
  | x :: xs, y =>
    let pair := mix turn i x y
    cut z i (fun j => (pair j).1) ::
      update turn z (i+1) xs (fun j => if i < j then (pair j).2 else y j)

theorem update_eq (turn : Turn A) (z : A) (i : Nat) (rs : List (Row A))
    (y v : Row A) (same : ∀ j, i ≤ j → v j = y j) :
    update turn z i (upper z i rs) v = upper z i (insert turn i rs y) := by
  induction rs generalizing i y v with
  | nil => rfl
  | cons x xs ih =>
    have eq (j : Nat) (h : i ≤ j) : mix turn i (cut z i x) v j = mix turn i x y j := by
      simp [mix, cut, h, same i (Nat.le_refl i), same j h]
    simp only [upper, update, insert, List.cons.injEq]
    constructor
    · funext j
      by_cases h : i ≤ j
      · simp only [cut, ite_eq_left h]
        exact congrArg Prod.fst (eq j h)
      · simp [cut, h]
    · apply ih
      intro j h
      rw [ite_eq_left (show i < j from h), eq j (Nat.le_of_lt h)]

theorem fold_eq (turn : Turn A) (z : A) (rs input : List (Row A)) :
    input.foldl (update turn z 0) (upper z 0 rs) =
      upper z 0 (input.foldl (insert turn 0) rs) := by
  induction input generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, update_eq turn z 0 rs x x (fun _ _ => rfl), ih, List.foldl_cons]

theorem blocks_eq (turn : Turn A) (z : A) (rs : List (Row A)) (blocks : List (List (Row A))) :
    blocks.foldl (fun r block => block.foldl (update turn z 0) r) (upper z 0 rs) =
      upper z 0 (blocks.flatten.foldl (insert turn 0) rs) := by
  rw [← List.foldl_flatten, fold_eq]

end Yulang.BlockQR
