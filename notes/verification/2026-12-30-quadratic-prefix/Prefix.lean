import Std

namespace Prefix

theorem period (s : Nat → Int) (h : ∀ i, s (i+2) = s (i+1) - s i) (i : Nat) :
    s (i+6) = s i := by
  have a := h i
  have b := h (i+1)
  have c := h (i+2)
  have d := h (i+3)
  have e := h (i+4)
  grind

theorem reduced (s : Nat → Int) (h : ∀ i, s (i+2) = s (i+1) - s i) (n : Nat) :
    s n = s (n%6) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases step : n < 6
    · rw [Nat.mod_eq_of_lt step]
    · rw [← show s (n-6+6) = s n by rw [show n-6+6=n by omega],
          period s h, ih (n-6) (by omega), show (n-6)%6 = n%6 by omega]

-- The entries are coefficients, independent of the values of s.
theorem coefficients (s f : Nat → Int) (h : ∀ i, s (i+2) = s (i+1) + s i)
    (z : f 0 = 0) (o : f 1 = 1) (step : ∀ i, f (i+2) = f (i+1) + f i)
    (k : Nat) : ∀ i, s (i+k+1) = f (k+1)*s (i+1) + f k*s i := by
  induction k with
  | zero => intro i; simp [z,o]
  | succ k ih =>
    intro i
    rw [show i + k.succ + 1 = i+1+k+1 by omega, ih (i+1), h i, step k]
    grind

theorem negative (s : Nat → Int) (h : ∀ i, s (i+2) = s i - s (i+1)) (i : Nat) :
    (-1 : Int)^(i+2) * s (i+2) =
      (-1 : Int)^(i+1) * s (i+1) + (-1 : Int)^i * s i := by
  rw [h, Int.pow_succ, Int.pow_succ]
  grind

#print axioms period
#print axioms reduced
#print axioms coefficients
#print axioms negative
end Prefix
