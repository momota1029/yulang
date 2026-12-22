import Std

/-! Exact algebra before quadrature. These statements do not specify
a rounding model or an error estimate for the integration. -/
namespace Yulang.Statistics.Concentrated

variable {K : Type} [Lean.Grind.CommRing K]

theorem splitProduct (a b x y : K) :
    (a+b)*(x+y) = a*x + (a*y + b*x + b*y) := by grind

theorem displacement (a b x y : K) (total : x+y = 1) :
    x*(a+b)-a = -(y*(a+b)-b) := by grind

-- In the scaled beta density the two linear terms cancel, and
-- contributions of the two quadratic terms sum to the normal kernel.
theorem betaQuadratic (a b u v p q t : K) (weights : p+q = 1)
    (first : a*u^2 = q) (second : b*v^2 = p) :
    a*(t*u)^2 + b*(t*v)^2 = t^2 := by
  calc
    _ = (a*u^2+b*v^2)*t^2 := by grind
    _ = t^2 := by rw [first, second]; grind

theorem remainder (a d logTerm : K) :
    (a-1)*(logTerm-d)-d = a*(logTerm-d)-logTerm := by grind

-- A positive abscissa and its reflection give one pair of
-- evaluation points in the interval with midpoint m.
theorem reflected (m r x : K) : (m-r*x)+(m+r*x) = 2*m := by grind

theorem pairedWeights (r w v : K) :
    r*w*(v+v) = 2*r*w*v := by grind

end Yulang.Statistics.Concentrated
