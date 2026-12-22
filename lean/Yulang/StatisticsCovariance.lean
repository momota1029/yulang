import Std

/-! Scaling and finite quadratic forms behind covariance estimation and
Hotelling tests. Equalities use a commutative ring and explicit divisors. -/
namespace Yulang.Statistics.Covariance

variable {K : Type} [Lean.Grind.CommRing K]

def total : List K → K
  | [] => 0
  | x :: xs => x + total xs

def shrink (w target x : K) := (1-w)*x + w*target

theorem combine (w target : K) (diag : List K) :
    total (diag.map (shrink w target)) =
    (1-w)*total diag + w*total (diag.map fun _ => target) := by
  induction diag with
  | nil => simp only [total, List.map_nil]; grind
  | cons x xs ih =>
    simp only [List.map_cons, total, ih, shrink]
    grind

theorem trace (w target : K) (diag : List K)
    (average : total (diag.map fun _ => target) = total diag) :
    total (diag.map (shrink w target)) = total diag := by
  rw [combine, average]
  grind

-- The distance to the scalar target contracts entry by entry.
theorem deviation (w target x : K) :
    shrink w target x - target = (1-w)*(x-target) := by
  unfold shrink
  grind

-- If S is the sum of squared entries and t is the trace, the
-- normalized OAS numerator and denominator share the factor p^2.
theorem oas (p n t s m a : K) (tr : p*m = t) (avg : p*p*a = s) :
    p*p*(a + m*m) = s + t*t ∧
    p*(n+1)*(p*a - m*m) = (n+1)*(s - t*m) := by
  rw [← tr, ← avg]
  constructor <;> grind

-- Pooled covariance consists of two independent sums of squares.
theorem pool (a b s t pooled : K) (law : (a+b)*pooled = a*s+b*t) :
    (a+b)*(pooled-s) = b*(t-s) := by grind

theorem effectiveSize (a b r invA invB : K)
    (ha : a*invA = 1) (hb : b*invB = 1)
    (combined : (a+b)*r = a*b) :
    a*b*(r*(invA+invB)-1) = 0 := by grind

-- A one-dimensional one-sample T² statistic reduces to a squared t.
theorem oneDimension (n diff variance tSquared t se : K)
    (stat : variance*tSquared = n*diff*diff) (definition : se*t = diff)
    (standard : n*se*se = variance) :
    variance*(tSquared-t*t) = 0 := by grind

-- Invert the F scaling for the simultaneous projection half-width.
theorem region (df p critical threshold width scale : K)
    (convert : (df-p+1)*threshold = df*p*critical)
    (project : width*width = threshold*scale) :
    (df-p+1)*(width*width) = df*p*critical*scale := by
  rw [project]
  grind

end Yulang.Statistics.Covariance
