import Std

namespace Descending

def mirror (n k : Nat) := n - 1 - k

theorem reversed (n : Nat) :
    (List.range n).map (mirror n) = (List.range n).reverse := by
  apply List.ext_getElem
  · simp
  intro i h h'
  simp [List.getElem_reverse, mirror]

theorem strict (n : Nat) (lt : Nat → Nat → Prop)
    (trans : ∀ i j k, i < j → j < k → k < n → lt j i → lt k j → lt k i)
    (down : ∀ i, i + 1 < n → lt (i + 1) i) :
    ((List.range n).map (mirror n)).Pairwise lt := by
  have chain (i j : Nat) (less : i < j) (bound : j < n) : lt j i := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i = j
      · subst i
        exact down j bound
      · exact trans i j (j+1) (by omega) (by omega) bound
          (ih (by omega) (by omega)) (down j bound)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range] at hi hj
  unfold mirror
  exact chain _ _ (by omega) (by omega)

/-- A group [lo,hi) in a decreasing input occupies [n-hi,n-lo)
    in the result. The kth answer is lo + (k - (n-hi)). -/
def index (n lo hi k : Nat) := lo + (k - (n - hi))

theorem group (n lo hi k : Nat) (h : hi ≤ n) (a : n-hi ≤ k) (b : k < n-lo) :
    lo ≤ index n lo hi k ∧ index n lo hi k < hi ∧
    n - hi + (index n lo hi k - lo) = k ∧
    lo ≤ mirror n k ∧ mirror n k < hi := by
  unfold index mirror
  omega

theorem stable (n lo hi i j : Nat) (a : n-hi ≤ i) (lt : i < j) :
    index n lo hi i < index n lo hi j := by
  unfold index
  omega

#print axioms reversed
#print axioms strict
#print axioms group
#print axioms stable
end Descending
