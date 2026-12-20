import Yulang.ColumnSum

/-! Ordered reductions over aligned rows. The predicate is a pure
    observation of the row. Each accumulator reads only its own previous
    value. No commutativity, associativity or exact rounding is assumed. -/
namespace Yulang.FilteredColumns

variable {Row A B : Type}

def step (keep : Row → Bool) (update : A → Row → A) (a : A) (x : Row) :=
  if keep x then update a x else a

theorem filtered_eq (keep : Row → Bool) (update : A → Row → A)
    (seed : A) (rows : List Row) :
    rows.foldl (step keep update) seed = (rows.filter keep).foldl update seed := by
  induction rows generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [step, h, ← ih]

-- Any finite tuple can be built by pairing two independent updates.
theorem pair_eq (keep : Row → Bool) (f : A → Row → A) (g : B → Row → B)
    (a : A) (b : B) (rows : List Row) :
    rows.foldl (step keep (fun p x => (f p.1 x, g p.2 x))) (a,b) =
      ((rows.filter keep).foldl f a, (rows.filter keep).foldl g b) := by
  rw [filtered_eq]
  generalize rows.filter keep = xs
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih => exact ih _ _

theorem count_eq (keep : Row → Bool) (n : Int) (rows : List Row) :
    rows.foldl (step keep (fun a _ => a + 1)) n =
      n + ((rows.filter keep).length : Int) := by
  rw [filtered_eq]
  generalize rows.filter keep = xs
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.length_cons]
    omega

open ColumnSum in
theorem word_eq (keep : Row → Bool) (project : Row → Int64) (a : Acc) (rows : List Row) :
    value (rows.foldl (step keep (fun s x => add s (project x))) a) =
      (rows.filter keep).foldl (fun s x => s + (project x).toInt) (value a) := by
  rw [filtered_eq]
  generalize rows.filter keep = xs
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, add_eq]

-- A specialized prefix and an interpreted suffix share the same state.
theorem resume_eq (keep : Row → Bool) (update : A → Row → A)
    (seed : A) (front back : List Row) :
    back.foldl (step keep update) ((front.filter keep).foldl update seed) =
      (front ++ back).foldl (step keep update) seed := by
  rw [List.foldl_append, filtered_eq keep update seed front]

end Yulang.FilteredColumns
