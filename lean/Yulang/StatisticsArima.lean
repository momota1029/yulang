import Std

/-! Scalar ARMA recurrences, differencing and accumulation of independent
innovation variances. These do not assert stochastic assumptions or optimizer
convergence. -/
namespace Yulang.Statistics.Arima

variable {K : Type} [Lean.Grind.CommRing K]

def innovation (x c ar ma : K) := x - (c+ar+ma)

theorem reconstruct (x c ar ma : K) :
    innovation x c ar ma + (c+ar+ma) = x := by
  unfold innovation
  grind

theorem recenter (x m c phi theta e : K) :
    m + c + phi*(x-m) + theta*e =
    (c + (1-phi)*m) + phi*x + theta*e := by grind

theorem oneDifference (x y : K) : (y-x)+x = y := by grind

theorem twoDifferences (x y z : K) :
    ((z-y)-(y-x))+(y-x)+y = z := by grind

theorem stepDown (x y k u : K) (inv : (1-k*k)*u = 1) :
    ((x-k*y)+k*(y-k*x))*u = x := by grind

theorem errorVariance (left right cross weight : K) (independent : cross = 0) :
    left + 2*weight*cross + weight^2*right = left + weight^2*right := by grind

theorem sensitivity (x theta old shift : K) :
    (x-theta*(old+shift)) - (x-theta*old) = -(theta*shift) := by grind

end Yulang.Statistics.Arima
