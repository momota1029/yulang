import Std

namespace IntervalFill

theorem same (xs : List α) (f : α → β) (v : β)
    (h : ∀ x ∈ xs, f x = v) :
    xs.map f = List.replicate xs.length v := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.length_cons, List.replicate_succ,
      h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem append (xs : List α) (f : α → β) (v : β)
    (h : ∀ x ∈ xs, f x = v) (init : List β) :
    xs.foldl (fun acc x => acc ++ [f x]) init = init ++ List.replicate xs.length v := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih (fun x hx => h x (by simp [hx])), h a (by simp),
        List.length_cons, List.replicate_succ]
    simp

#print axioms same
#print axioms append
end IntervalFill
