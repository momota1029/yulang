import Std

/-! Conditioning and density calculations, stated for exact algebra.
The block identities use one observed and one unobserved component.
The randomized algorithm and its distribution are outside this model. -/
namespace Yulang.Statistics.Vectors

variable {K : Type} [Lean.Grind.CommRing K]

-- Sampling by a lower triangular factor.
theorem color (a b c u v : K) :
    (a*u + b*v)^2 + (c*v)^2 =
      u*u*(a*a) + 2*u*v*(a*b) + v*v*(b*b+c*c) := by grind

-- This is the determinant identity behind the conditional variance.
theorem schur (a b c inv : K) (unit : a*inv = 1) :
    a*(c - b*inv*b) = a*c - b*b := by grind

-- The conditional residual and the observed component complete the
-- joint quadratic form for a symmetric 2x2 scale matrix.
theorem condition (a b c x y inv : K) (unit : a*inv = 1) :
    (x*x*inv)*(a*c-b*b) + a*(y-b*inv*x)^2 =
      c*x*x - 2*b*x*y + a*y*y := by grind

-- Scaling the Schur complement for the conditional t density
-- cancels the degrees of freedom in the inner quadratic term.
theorem studentScale (df p q base adjusted r : K)
    (scale : adjusted*(df+p) = base*(df+q)) :
    (df+p)*adjusted + r = base*(df+q)+r := by grind

-- With a shared precision matrix, the quadratic term in a new
-- row cancels when taking differences between classes.
theorem commonQuadratic (x a b precision : K) :
    precision*(x-a)^2 - precision*(x-b)^2 =
      precision*(2*x*(b-a)+a*a-b*b) := by grind

-- The normalization step is invariant to a common rescaling of
-- all weights, for positive weights with nonzero normalizers.
theorem normalize (factor x total inv resized : K)
    (old : total*inv = 1) (new : (factor*total)*resized = 1) :
    factor*x*resized = x*inv := by
  calc
    _ = (factor*x*resized)*(total*inv) := by rw [old]; grind
    _ = x*inv*((factor*total)*resized) := by grind
    _ = x*inv := by rw [new]; grind

-- For a diagonal projection onto a subset, component order follows
-- the supplied indices, even when they are not increasing.
def select (atIndex : J → I) (s : I → I → V) :=
  fun i j => s (atIndex i) (atIndex j)

theorem marginal (first : J → I) (next : L → J) (s : I → I → V) :
    select next (select first s) = select (first ∘ next) s := rfl

end Yulang.Statistics.Vectors
