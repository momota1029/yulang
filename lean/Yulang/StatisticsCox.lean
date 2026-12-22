import Std

/-! Linear solves and risk-set reductions for proportional hazards. -/
namespace Yulang.Statistics.Cox

-- A factored system A = L Lᵀ is solved by forward and backward
-- substitution. No explicit inverse is needed for this step.
theorem solve (matrix lower upper : V → V)
    (factor : ∀ x, matrix x = lower (upper x)) (x y b : V)
    (forward : lower y = b) (backward : upper x = y) : matrix x = b := by
  rw [factor, backward, forward]

theorem quadratic (inner : V → V → R) (lower upper : V → V)
    (adjoint : ∀ x y, inner (lower x) y = inner x (upper y))
    (x y b : V) (forward : lower y = b) (backward : upper x = y) :
    inner b x = inner y y := by rw [← forward, adjoint, backward]

variable {R : Type} [Lean.Grind.CommRing R]

-- At the j-th failure within a tied block, subtracting j/d of the
-- failure sum from the whole risk set is equivalent to retaining
-- (d-j)/d of that block alongside all non-failures. This holds separately
-- for the zeroth, first and second moment accumulators.
theorem efron (other deaths fraction : R) :
    other + deaths - fraction * deaths = other + (1-fraction)*deaths := by grind

-- The first term for a tied block is identical under both schemes.
theorem first (other deaths : R) :
    other + (1-0)*deaths = other + deaths := by grind

-- A common scale factor on all weights preserves a weighted mean.
theorem rescale (numerator denominator mean factor : R)
    (balance : denominator*mean = numerator) :
    (factor*denominator)*mean = factor*numerator := by
  calc
    _ = factor*(denominator*mean) := by grind
    _ = _ := by rw [balance]

-- Centering weighted second moments leaves the covariance unchanged
-- when the same constant is subtracted from every row of the risk set.
theorem centered (firstX firstY second a b : R) :
    (second - a*firstY - b*firstX + a*b) - (firstX-a)*(firstY-b) =
      second - firstX*firstY := by grind

-- Changing a reference hazard and the inverse relative-risk factor
-- together keeps the cumulative hazard for a given row unchanged.
theorem baseline (h r factor inv : R) (nz : factor*inv = 1) :
    (h*factor)*(r*inv) = h*r := by
  calc
    _ = h*r*(factor*inv) := by grind
    _ = h*r := by rw [nz]; grind

end Yulang.Statistics.Cox
