import Std

/-! A total, read-only predicate on an aligned window. Stop *before* the
    first marked input. That input belongs to the original VM. -/
namespace FirstMatch

variable {α : Type} (p : α → Bool)

def first : List α → Nat
  | [] => 0
  | x :: xs => if p x then 0 else first xs + 1

theorem fused (xs : List α) :
    first p xs = first id (xs.map p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, first, id, ih]

theorem bounded (xs : List α) :
    first p xs ≤ xs.length := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    simp only [first, List.length_cons]
    split <;> omega

theorem append (xs ys : List α) :
    first p (xs ++ ys) =
      if first p xs = xs.length then xs.length + first p ys else first p xs := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    cases h : p x <;> simp [first, h, ih]
    split <;> omega

theorem resume (xs : List α) :
    match xs.drop (first p xs) with
    | [] => first p xs = xs.length
    | y :: _ => p y = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x with
    | true => simp [first, h]
    | false =>
      simp only [first, h, Bool.false_eq_true, ite_false, List.drop_succ_cons,
        List.length_cons]
      cases eq : xs.drop (first p xs) <;> simp_all

#print axioms fused
#print axioms bounded
#print axioms append
#print axioms resume
end FirstMatch
