import Std

/-! Exact scalar identities behind M-estimation and the two-sided
residual formulation of quantile regression. In the last identities,
s = q - d, t = 1 - q + d. Feasibility and positivity are prerequisites.
These facts do not prove numerical convergence or estimator properties. -/
namespace Yulang.Statistics.RobustRegression

variable {K : Type} [Lean.Grind.CommRing K]

theorem clippedWeight (e c w : K) (clip : w*e = c) (x : K) :
    w*e*x = c*x := by grind

theorem huberJoin (c : K) : 2*c*c-c^2 = c^2 := by grind

theorem bisquare (r : K) :
    (1-r^2)^2 - 4*r^2*(1-r^2) = (1-r^2)*(1-5*r^2) := by grind

theorem pinball (q u v : K) :
    q*(u-v)+v = q*u+(1-q)*v := by grind

theorem dualGap (y fitted u v q d : K) (residual : y-fitted = u-v) :
    q*u + (1-q)*v - d*(y-fitted) = u*(q-d) + v*(1-q+d) := by grind

theorem complementPositive (u s du dd : K) :
    (u+du)*(s-dd) = u*s + (s*du-u*dd) - du*dd := by grind

theorem complementNegative (v t dv dd : K) :
    (v+dv)*(t+dd) = v*t + (t*dv+v*dd) + dv*dd := by grind

theorem eliminate (du dv dd a b u v s t : K)
    (pos : s*du - u*dd = a) (neg : t*dv + v*dd = b) :
    s*t*(du-dv) = a*t-b*s+(u*t+v*s)*dd := by
  have hp := congrArg (· * t) pos
  have hn := congrArg (· * s) neg
  grind

theorem dualUpdate (q d step dd : K) :
    (q-d)-step*dd = q-(d+step*dd) ∧
    (1-q+d)+step*dd = 1-q+(d+step*dd) := by grind

end Yulang.Statistics.RobustRegression
