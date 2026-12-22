import Std

/-! Conjugate regression in prior-standardized coordinates. The square
identities hold for an exact commutative ring. They do not establish
a distributional identity or the accuracy of the numerical QR solver. -/
namespace Yulang.Statistics.BayesLm

variable {K : Type} [Lean.Grind.CommRing K]

def loss (z x r : K) := z^2 + (r-x*z)^2

theorem centeredResponse (y x center scale z : K) :
    y-x*(center+scale*z) = (y-x*center)-(x*scale)*z := by grind

theorem completion (x r z u : K) (h : (1+x^2)*u = x*r) :
    loss z x r = loss u x r + (1+x^2)*(z-u)^2 := by
  unfold loss
  grind

theorem squaredRoot (u x z : K) :
    (x*u)^2 * z^2 = (x*(u*z))^2 := by grind

theorem predictionIncrement (b h : K) :
    b*(1+h) - b*h = b := by grind

theorem updateShape (n m a half : K) :
    (a + half*n) + half*m = a + half*(n+m) := by grind

def logEvidence (u v logJac n c : K) := v-u-logJac-n*c

theorem sequentialEvidence (u v w a b n m c : K) :
    logEvidence u v a n c + logEvidence v w b m c =
      logEvidence u w (a+b) (n+m) c := by
  unfold logEvidence
  grind

end Yulang.Statistics.BayesLm
