import Std

/-! Sufficient statistics used by the conjugate update routines.
    These results concern the update algebra, not a construction of
    conditional probability measures or numerical quadrature. -/
namespace Yulang.Statistics.Bayes

theorem failures (hits1 total1 hits2 total2 : Nat)
    (first : hits1 ≤ total1) (second : hits2 ≤ total2) :
    total1 + total2 - (hits1 + hits2) =
      (total1 - hits1) + (total2 - hits2) := by omega

variable {K : Type} [Lean.Grind.CommRing K]

-- Counts and either failures or exposure are added independently.
theorem counts (a b x y v w : K) :
    ((a + x) + y, (b + v) + w) = (a + (x + y), b + (v + w)) := by
  apply Prod.ext <;> dsimp <;> grind

-- The same assertion holds pointwise for the concentrations of a
-- categorical model over any label type.
theorem categories (a x y : I → K) :
    (fun i => (a i + x i) + y i) = (fun i => a i + (x i + y i)) := by
  funext i
  grind

-- In precision coordinates, the weighted mean is a single interpolation.
theorem precision (a b m x share : K) (ratio : (a+b)*share = b) :
    (a+b)*(m+share*(x-m)) = a*m + b*x := by
  calc
    _ = (a+b)*m + (a+b)*share*(x-m) := by grind
    _ = a*m + b*x := by rw [ratio]; grind

-- Complete the square for the unknown mean. Multiply through by k+n
-- before using the weighted mean equation. The last term is precisely
-- the between-batch contribution to twice the inverse-gamma scale.
theorem completeSquare (k n m x newMean theta : K)
    (mean : (k+n)*newMean = k*m+n*x) :
    (k+n)*(k*(theta-m)*(theta-m) + n*(theta-x)*(theta-x)) =
      ((k+n)*(theta-newMean))*((k+n)*(theta-newMean)) + k*n*(m-x)*(m-x) := by
  have shift : (k+n)*(theta-newMean) = (k+n)*theta - (k*m+n*x) := by grind
  rw [shift]
  grind

-- The predictive variance for a future independent observation adds
-- measurement variance to uncertainty about its latent mean.
theorem predictive (noise total variance strength : K)
    (meanVariance : strength*variance = noise) (combined : total = variance+noise) :
    strength*total = (strength+1)*noise := by grind

end Yulang.Statistics.Bayes
