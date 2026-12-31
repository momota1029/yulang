import Std

/-!
One private column starts with m elements and receives exactly one append per
completed iteration. A checked index starts at a and advances by one too.
The value appended on each step is arbitrary. The lemmas concern list reads,
not the recognition of this loop, machine-integer arithmetic or publication.
-/
namespace Yulang.Append

variable {α : Type} {xs : List α} {a m j : Nat}

/-- The same valid element is read on either side of the append. -/
theorem before (size : xs.length = m + j) (lt : a < m) (x : α) :
    a + j < xs.length ∧
    ∃ y, xs[a + j]? = some y ∧ (xs ++ [x])[a + j]? = some y := by
  have live : a + j < xs.length := size.symm ▸ Nat.add_lt_add_right lt j
  exact ⟨live, xs[a + j], List.getElem?_eq_getElem live,
         (List.getElem?_append_left live).trans (List.getElem?_eq_getElem live)⟩

/-- At the frontier only the read following the append can use its value. -/
theorem appended (size : xs.length = m + j) (eq : a = m) (x : α) :
    xs[a + j]? = none ∧ (xs ++ [x])[a + j]? = some x := by
  rw [eq, ← size]
  exact ⟨List.getElem?_eq_none (Nat.le_refl _), List.getElem?_concat_length⟩

/-- One append cannot make a farther read valid. -/
theorem beyond (size : xs.length = m + j) (gt : m < a) (x : α) :
    xs[a + j]? = none ∧ (xs ++ [x])[a + j]? = none := by
  have past : xs.length < a + j := size.symm ▸ Nat.add_lt_add_right gt j
  refine ⟨List.getElem?_eq_none (Nat.le_of_lt past), List.getElem?_eq_none ?_⟩
  rw [List.length_append]
  exact past

/-- The next step uses the same initial length and index. -/
theorem advance (size : xs.length = m + j) (a : Nat) (x : α) :
    (xs ++ [x]).length = m + (j + 1) ∧ (a + j) + 1 = a + (j + 1) := by
  rw [List.length_append, size]
  exact ⟨Nat.add_assoc m j 1, Nat.add_assoc a j 1⟩

#print axioms before
#print axioms appended
#print axioms beyond
#print axioms advance

end Yulang.Append
