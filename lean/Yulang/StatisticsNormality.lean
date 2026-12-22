import Std

/-! Algebraic parts of normal scores and normality statistics.
This does not assert distributional calibration of any approximation. -/
namespace Yulang.Statistics.Normality

variable {K : Type} [Lean.Grind.CommRing K]

-- Evaluate the two Shapiro-Wilk corrections with a shared form.
-- The outer factor v is applied after the polynomial has been evaluated.
theorem correction (a b c d e v : K) :
    let tail := c+v*(d-e*v)
    (a+v*(b+v*tail))*v = a*v+b*v^2+c*v^3+d*v^4-e*v^5 := by
  dsimp
  grind

-- Symmetric coefficients allow an inner product with the centered
-- order statistics to be computed from pairs, even at a large offset.
theorem pair (a x y m : K) :
    a*(y-m) + (-a)*(x-m) = a*(y-x) := by grind

-- Replacing two extreme pairs and rescaling the remaining weights
-- preserves their unit squared norm when the scaling equation holds.
theorem normalize (a b rest factor : K)
    (scale : factor^2*rest = 1-2*(a^2+b^2)) :
    2*a^2 + 2*b^2 + factor^2*rest = 1 := by grind

-- The expansion of the squared residual after projection.
theorem residualTerm (x a b : K) :
    (x-b*a)^2 = x*x - 2*b*(x*a) + b^2*(a*a) := by grind

-- If b is the fitted coefficient, sum the expansion and recover
-- the unexplained fraction directly (when both norms are nonzero).
theorem residual (xx xa aa b inv : K) (fitted : aa*b = xa) (scale : xx*inv = 1) :
    (xx-2*b*xa+b^2*aa)*inv + b*xa*inv = 1 := by grind

-- For three sorted observations with successive gaps u and v, the
-- W ratio can be written in terms of the full range and the gap imbalance.
theorem triple (u v : K) :
    3*(u+v)^2 + (u-v)^2 = 2*(u^2+(u+v)^2+v^2) := by grind

-- Reversing the sign of all observations flips the skew component
-- without changing the squared omnibus statistic.
theorem reflected (skew kurt : K) : (-skew)^2 + kurt^2 = skew^2 + kurt^2 := by grind

end Yulang.Statistics.Normality
