import Std

namespace TwoRuns

structure At (p n i j k : Nat) : Prop where
  left : i ≤ p
  right : p ≤ j
  bound : j ≤ n
  count : i + j = p + k

variable {p n i j k : Nat}

theorem start (le : p ≤ n) : At p n 0 p 0 := by constructor <;> omega

theorem available (a : At p n i j k) (more : k < n) :
    (i = p → j < n) ∧ (j = n → i < p) := by
  obtain ⟨_, _, _, _⟩ := a
  omega

def takeLeft (p n i j : Nat) (before : Bool) : Bool :=
  decide (i < p) && (decide (j = n) || !before)

theorem step (a : At p n i j k) (more : k < n) (before : Bool) :
    if takeLeft p n i j before then
      i < p ∧ At p n (i+1) j (k+1)
    else
      j < n ∧ At p n i (j+1) (k+1) := by
  obtain ⟨_, _, _, _⟩ := a
  unfold takeLeft
  split <;> rename_i h <;> simp at h <;> constructor <;> try constructor
  all_goals omega

theorem tied (left : i < p) : takeLeft p n i j false = true := by
  simp [takeLeft, left]

theorem complete (a : At p n i j n) : i = p ∧ j = n := by
  obtain ⟨_, _, _, _⟩ := a
  omega

#print axioms start
#print axioms available
#print axioms step
#print axioms tied
#print axioms complete
end TwoRuns
