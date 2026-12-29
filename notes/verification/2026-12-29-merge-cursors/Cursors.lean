import Std

namespace MergeCursors

structure At (m e i j k : Nat) : Prop where
  left : i ≤ m
  right : m ≤ j
  bound : j ≤ e
  balance : i + j = m + k

theorem start (b w : Nat) : At (b+w) (b+w+w) b (b+w) b := by
  constructor <;> omega

variable {m e i j k n : Nat}

theorem enough (a : At m e i j k) (inside : k < n) : i < n := by
  obtain ⟨_, _, _, _⟩ := a
  omega

theorem takeLeft (a : At m e i j k) (has : i < m) :
    At m e (i+1) j (k+1) := by
  obtain ⟨_, _, _, _⟩ := a
  constructor <;> omega

theorem takeRight (a : At m e i j k) (has : j < e) :
    At m e i (j+1) (k+1) := by
  obtain ⟨_, _, _, _⟩ := a
  constructor <;> omega

theorem rightAvailable (a : At m e i j k) (inside : k < n) (leftEmpty : ¬ i < m) :
    j = k ∧ j < n := by
  obtain ⟨_, _, _, _⟩ := a
  omega

theorem complete (a : At m e i j k) : i = m ∧ j = e ↔ k = e := by
  obtain ⟨_, _, _, _⟩ := a
  omega

#print axioms start
#print axioms enough
#print axioms takeLeft
#print axioms takeRight
#print axioms rightAvailable
#print axioms complete
theorem stop (a : At m e i j k) (inside : k < n) (beforeEnd : k < e) :
    (j < min e n ↔ j < e ∧ j < n) ∧
    (i = m → j < min e n) ∧
    (k + 1 < n → (k + 1 = min e n ↔ k + 1 = e)) := by
  obtain ⟨_, _, _, _⟩ := a
  omega

#print axioms stop
end MergeCursors
