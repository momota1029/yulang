import Std

namespace SortedBlocks

def start (p span : Nat) := p / span * span

theorem before (p span : Nat) : start p span ≤ p :=
  Nat.div_mul_le_self p span

theorem next (p span : Nat) (h : 0 < span) :
    start p (2 * span) ≤ start p span := by
  unfold start
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.le_div_iff_mul_le h, Nat.mul_assoc]
  exact Nat.div_mul_le_self _ _

def untouched (a b : Nat → Nat) (n : Nat) :=
  ∀ k, k < n → a k = k ∧ b k = k

/-- Swap buffers after writing a suffix. Both prefixes are still the
    original indices at the next (doubled) span. -/
theorem swap (p span : Nat) (h : 0 < span) (a b result : Nat → Nat)
    (keep : untouched a b (start p span)) :
    untouched (fun k => if k < start p span then b k else result k)
      a (start p (2 * span)) := by
  intro k hk
  have bound := Nat.lt_of_lt_of_le hk (next p span h)
  simpa [bound] using (keep k bound).symm

#print axioms before
#print axioms next
#print axioms swap
end SortedBlocks
