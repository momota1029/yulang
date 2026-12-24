import Std

/-!
§6.2. The evidence for Eq T supplies a predicate, with no assumption
of reflexivity, symmetry or transitivity. In particular no shared-storage
test may turn a failed element comparison into a successful comparison.
-/
namespace Yulang.CollectionEquality

variable {α : Type} (eq : α → α → Bool)

def optional : Option α → Option α → Bool
  | none, none => true
  | some x, some y => eq x y
  | _, _ => false

theorem optional_iff (x y : Option α) :
    optional eq x y = true ↔
      (x = none ∧ y = none) ∨ ∃ a b, x = some a ∧ y = some b ∧ eq a b = true := by
  cases x <;> cases y <;> simp [optional]

/-- All and only corresponding positions are compared. -/
theorem list_iff (xs ys : List α) :
    xs.isEqv ys eq = true ↔ xs.length = ys.length ∧
      ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → eq x y = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.isEqv]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.isEqv]
    | cons y ys =>
      rw [List.isEqv_cons_cons, Bool.and_eq_true, ih]
      simp only [List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨hxy, len, h⟩
        refine ⟨len, ?_⟩
        rintro (_ | i) a b ha hb
        · simp at ha hb
          exact ha ▸ hb ▸ hxy
        · exact h i a b ha hb
      · rintro ⟨len, h⟩
        exact ⟨h 0 _ _ rfl rfl, len, fun i a b => h (i + 1) a b⟩

/-- Packed optional columns have one length per row and a dense stream
of present elements. Lengths distinguish none from some emptyCollection. -/
theorem packed_iff (xs ys : List (Option α)) :
    xs.isEqv ys (optional eq) = true ↔
      xs.map (fun x => x.toList.length) = ys.map (fun y => y.toList.length) ∧
      (xs.filterMap id).isEqv (ys.filterMap id) eq = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.isEqv]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.isEqv]
    | cons y ys =>
      rw [List.isEqv_cons_cons, Bool.and_eq_true, ih]
      cases x <;> cases y <;> simp [optional, List.isEqv_cons_cons, and_left_comm]

private theorem append_iff (xs ys us vs : List α) (h : xs.length = ys.length) :
    (xs ++ us).isEqv (ys ++ vs) eq = true ↔
      xs.isEqv ys eq = true ∧ us.isEqv vs eq = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [List.isEqv]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, List.isEqv_cons_cons, Bool.and_eq_true, ih ys h, and_assoc]

/-- Ragged rows compare by their length vector and their concatenated
elements, even when one or more rows are empty. -/
theorem ragged_iff (xs ys : List (List α)) :
    xs.isEqv ys (fun x y => x.isEqv y eq) = true ↔
      xs.map List.length = ys.map List.length ∧ xs.flatten.isEqv ys.flatten eq = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.isEqv]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.isEqv]
    | cons y ys =>
      simp only [List.isEqv_cons_cons, Bool.and_eq_true, ih, List.map_cons,
        List.cons.injEq, List.flatten_cons]
      by_cases h : x.length = y.length
      · rw [append_iff eq x y xs.flatten ys.flatten h]
        simp only [h, true_and, and_left_comm]
      · have ne : x.isEqv y eq ≠ true := fun he => h ((list_iff eq x y).mp he).1
        simp [h, ne]

end Yulang.CollectionEquality
