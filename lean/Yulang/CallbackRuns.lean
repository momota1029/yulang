import Yulang.RegisterCalls

/-!
One run records parameter guards of a single grant in lookup order.
New guards go on the outside of a value. Calls therefore transport
arguments in reverse order. Unwind and signed lookup use forward order.
-/
namespace Yulang.CallbackRuns

variable {α : Type}

/-- Extending the progression adds precisely one outer wrapper. Removing
that wrapper on a matching inverse leaves the old sequence intact. -/
theorem outer (s n d : Nat) :
    (List.range' s (n+1) d).reverse = (s + d*n) :: (List.range' s n d).reverse := by
  rw [← List.range'_append, List.reverse_append]
  simp [List.range'_succ]

/-- An arbitrary inverse action, including cancellation on mobile values. -/
theorem argument (visit : α → Nat → α) (x : α) (s m n d : Nat) :
    (List.range' s (m+n) d).reverse.foldl visit x =
      (List.range' s m d).reverse.foldl visit
        ((List.range' (s+d*m) n d).reverse.foldl visit x) := by
  rw [← List.range'_append, List.reverse_append, List.foldl_append]

theorem fixed (visit : α → Nat → α) (x : α) (h : ∀ i, visit x i = x) (ids : List Nat) :
    ids.foldl visit x = x := by
  induction ids with
  | nil => rfl
  | cons i ids ih => simp only [List.foldl_cons, h, ih]

/-- A single active interval covers all guards when it covers the endpoints. -/
theorem covered (s n d lo hi : Nat) (a : lo ≤ s) (b : s + d*(n-1) < hi)
    {id : Nat} (mem : id ∈ List.range' s n d) : lo ≤ id ∧ id < hi := by
  obtain ⟨i, lt, rfl⟩ := List.mem_range'.mp mem
  have := Nat.mul_le_mul_left d (show i ≤ n-1 by omega)
  omega

/-- A release removes the middle of a run. The split points must bound
exactly the guards being removed. Neither side is re-ordered. -/
theorem leave (keep : Nat → Bool) (s a b c d : Nat)
    (left : ∀ i, i < a → keep (s + d*i) = true)
    (middle : ∀ i, i < b → keep (s + d*(a+i)) = false)
    (right : ∀ i, i < c → keep (s + d*(a+b+i)) = true) :
    (List.range' s (a+b+c) d).reverse.filter keep =
      (List.range' (s+d*(a+b)) c d).reverse ++ (List.range' s a d).reverse := by
  rw [List.filter_reverse, ← List.range'_append, ← List.range'_append (m := a),
      List.filter_append, List.filter_append]
  have l : (List.range' s a d).filter keep = List.range' s a d := by
    apply List.filter_eq_self.mpr
    intro id mem
    obtain ⟨i, lt, rfl⟩ := List.mem_range'.mp mem
    exact left i lt
  have m : (List.range' (s+d*a) b d).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro id mem
    obtain ⟨i, lt, rfl⟩ := List.mem_range'.mp mem
    rw [Nat.add_assoc, ← Nat.mul_add, middle i lt]
    decide
  have r : (List.range' (s+d*(a+b)) c d).filter keep = List.range' (s+d*(a+b)) c d := by
    apply List.filter_eq_self.mpr
    intro id mem
    obtain ⟨i, lt, rfl⟩ := List.mem_range'.mp mem
    rw [Nat.add_assoc, ← Nat.mul_add, right i lt]
  rw [l, m, r, List.append_nil, List.reverse_append]

end Yulang.CallbackRuns
