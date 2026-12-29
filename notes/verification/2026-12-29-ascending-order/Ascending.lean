import Std

/-! A local check suffices for a stable permutation of finite values.
    The transitivity hypothesis is only needed on the given entries. -/
namespace Ascending

theorem identity (n : Nat) (lt : Nat → Nat → Prop)
    (trans : ∀ i j k, i < j → j < k → k < n →
      ¬ lt j i → ¬ lt k j → ¬ lt k i)
    (adjacent : ∀ i, i + 1 < n → ¬ lt (i + 1) i) :
    (List.range n).Pairwise (fun i j => i < j ∧ ¬ lt j i) := by
  have chain (i j : Nat) (less : i < j) (bound : j < n) : ¬ lt j i := by
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases h : i = k
      · subst i
        exact adjacent k bound
      · have hk : i < k := by omega
        exact trans i k (k+1) hk (Nat.lt_succ_self _) bound
          (ih hk (by omega)) (adjacent k bound)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_range]
  exact ⟨hij, chain i j hij (by simpa using hj)⟩

#print axioms identity
end Ascending
