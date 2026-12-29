import Std

/-! Exact identities for the count mixture. The assignments and parameters
    in these lemmas are supplied values. No claim about rounding, curvature
    tests or convergence of the outer iteration follows from them. -/
namespace Yulang.BiocMixtures

variable {K : Type} [Lean.Grind.CommRing K]

-- The factorial in (a)ₙ/n! can be incorporated at each step. The
-- numerator over the coordinates and the denominator at the total
-- then include the multinomial coefficient.
theorem factorial_step (term a n fact rising step : K)
    (initial : term * fact = rising)
    (ratio : step * (n + 1) = a + n) :
    (term * step) * (fact * (n + 1)) = rising * (a + n) := by
  grind

theorem common_scale (component evidence posterior scale : K)
    (normalized : evidence * posterior = component) :
    (evidence * scale) * posterior = component * scale := by
  grind

theorem empty_observation (weight other posterior : K)
    (normalized : weight + other = 1)
    (empty : (weight * 1 + other * 1) * posterior = weight * 1) :
    posterior = weight := by
  grind

-- Merge equal counts in a coordinate before evaluating its contribution
-- for all trial concentrations in the inner loop.
theorem merge_counts (r s contribution : K) :
    r * contribution + s * contribution = (r + s) * contribution := by
  grind

-- Group all rows with x > t before applying step t in the recurrence.
def tails (t : Nat) : List (Nat × K) → K
  | [] => 0
  | (x, r) :: xs => (if t < x then r else 0) + tails t xs

def prefixes (t : Nat) (f : Nat → K) : List (Nat × K) → K
  | [] => 0
  | (x, r) :: xs => r * f (min t x) + prefixes t f xs

theorem tail_step (t : Nat) (f : Nat → K) (rows : List (Nat × K)) :
    prefixes (t + 1) f rows =
      prefixes t f rows + tails t rows * (f (t + 1) - f t) := by
  induction rows with
  | nil =>
    unfold prefixes tails
    grind
  | cons row rows ih =>
    rcases row with ⟨x, r⟩
    simp only [prefixes, tails, ih]
    by_cases h : t < x
    · rw [ite_eq_left h, Nat.min_eq_left h, Nat.min_eq_left (Nat.le_of_lt h)]
      grind
    · rw [ite_eq_right h, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      grind

-- The negative Hessian in concentration coordinates, scaled on both
-- sides by diag(alpha), is diag(d) - b uuᵀ for uᵢ = alphaᵢ / total.
-- t and s stand for the sums of uᵢgᵢ/dᵢ and uᵢ²/dᵢ.
theorem rank_one_step (d g b s t h u delta total : K)
    (correction : (1 - b * s) * h = b * t)
    (coordinate : d * delta = g + u * h)
    (sumSteps : total = t + s * h) :
    d * delta - b * u * total = g := by
  grind

-- The fallback update is a scaled gradient step. A stationary point
-- keeps its concentration when the scale used by the update is invertible.
theorem fixed_step (a positivePart common prior candidate inverse : K)
    (update : candidate * common = a * positivePart + prior)
    (stationary : a * (positivePart - common) + prior = 0)
    (invertible : common * inverse = 1) :
    candidate = a := by
  grind

theorem scaled_curvature (a g d b : K) :
    a * (a * (d - b) - g) = (a * a * d - a * g) - a * a * b := by
  grind

end Yulang.BiocMixtures
