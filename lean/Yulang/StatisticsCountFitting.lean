import Std

/-! Scalar score equations for count data. The algebra takes the
supplied probabilities and sufficient statistics as inputs. -/
namespace Yulang.Statistics.CountFitting

variable {K : Type} [Lean.Grind.CommRing K]

-- The derivative with respect to the log odds is zero at hits/total.
theorem binomialScore (hits total inv : K) (unit : total*inv = 1) :
    hits-total*(hits*inv) = 0 := by grind

theorem poissonScore (total n mean : K) (aggregate : total = n*mean) :
    total-n*mean = 0 := by grind

-- Negative binomial probabilities use the number of failures.
-- The geometric model takes size = 1.
theorem negativeBinomialScore (r mean n total inv : K)
    (aggregate : total = n*mean) (unit : (r+mean)*inv = 1) :
    n*r-(n*r+total)*(r*inv) = 0 := by
  calc
    _ = n*r-(n*r)*((r+mean)*inv) := by grind
    _ = 0 := by rw [unit]; grind

-- Form the variance-minus-mean numerator before rounding sample moments.
theorem excess (n total squares m : K) (mean : total = n*m) :
    n*(squares-total)-total^2 = n*(squares-n*m^2-total) := by
  rw [mean]
  grind

-- In 2*(r+m)^2 times the score, isolate the first-order correction
-- to the rational multiplier without subtracting two almost equal ratios.
theorem multiplier (r m x : K) :
    (r+m)^2-r*(r+x) = r*(m-(x-m))+m^2 := by grind

-- Splitting the two logarithms into their linear term and remainder
-- cancels the linear contribution to the log mass.
theorem centeredMass (r k x y u v : K) (cancel : r*u+k*v = 0) :
    r*(x-u)+k*(y-v) = r*x+k*y := by grind

-- Recenter the three log-gamma factors at p*n, q*n and n.
-- Here g₁, g₂, g are log Γ(a), log Γ(b), log Γ(n) and
-- l, x, y are log n, log p, log q, respectively.
theorem scaledMass (a b n p q l x y g₁ g₂ g : K)
    (split : a+b = n) (weights : p+q = 1) :
    (a*(l+x)-p*n-g₁)+(b*(l+y)-q*n-g₂)-(n*l-n-g) =
      g-g₁-g₂+a*x+b*y := by
  have balance : p*n+q*n = n := by
    calc
      _ = (p+q)*n := by grind
      _ = n := by rw [weights]; grind
  grind

-- Once the implicit last category has been restored, all observed
-- proportions sum to one.
theorem lastCategory (p : K) : p+(1-p) = 1 := by grind

-- The step of the divided difference recurrence used at large size.
theorem dividedDifference (w v a b gap c : K) (rec : a-b = (w-v)*gap) :
    (c+w*a)-(c+v*b) = (w-v)*(a+v*gap) := by grind

end Yulang.Statistics.CountFitting
