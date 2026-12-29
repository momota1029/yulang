import Yulang.RegisterCalls

/-! A skipped row uses an identity for the operation, up to result
    normalization. The seed must already be normalized if no row hits. -/
namespace NeutralRows
variable {α β : Type}

theorem reduce (f : α → β → α) (norm : α → α) (test : β → Bool) (zero : β)
    (keep : ∀ a, norm (f a zero) = norm a)
    (compat : ∀ a b x, norm a = norm b → norm (f a x) = norm (f b x))
    (xs : List β) (a b : α) (same : norm a = norm b) :
    norm (xs.foldl (fun s x => f s (if test x then x else zero)) a) =
      norm (xs.foldl (fun s x => if test x then f s x else s) b) := by
  induction xs generalizing a b with
  | nil => exact same
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    cases test x
    · exact (keep a).trans same
    · exact compat a b x same

theorem untouched (norm : α → α) (seed : α) (valid : norm seed = seed)
    (f : α → β → α) (test : β → Bool) (xs : List β) (none : xs.any test = false) :
    norm (xs.foldl (fun s x => if test x then f s x else s) seed) = seed := by
  induction xs with
  | nil => exact valid
  | cons x xs ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at none
    simpa [none.1] using ih none.2

#print axioms reduce
#print axioms untouched
end NeutralRows
