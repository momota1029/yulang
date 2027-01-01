import Series

namespace Series

/-- Carry the previous bound instead of dividing to find it again. -/
theorem adjacent (n k : Nat) :
    let last := choose n k
    let next := choose (n+1) (k+1)
    (k+1 : Int) * next = (n+1 : Int) * last ∧
    next - last = choose n (k+1) ∧ 0 ≤ next - last := by
  dsimp only
  have h : choose (n+1) (k+1) - choose n k = choose n (k+1) := by
    rw [choose, Int.add_sub_cancel]
  refine ⟨?_, h, h.symm ▸ nonneg n (k+1)⟩
  rw [lastWeight, weight, Int.natCast_succ]

#print axioms adjacent
end Series
