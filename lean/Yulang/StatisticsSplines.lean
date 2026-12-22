import Std

/-! Algebra of basis functions. The endpoint, knot and derivative formulas
are exact polynomial identities, without a floating-point error estimate. -/
namespace Yulang.Statistics.Splines
variable {K : Type} [Lean.Grind.CommRing K]

theorem adjacentWeights (a b x inverse : K) (h : (b-a)*inverse = 1) :
    (x-a)*inverse + (b-x)*inverse = 1 := by grind

theorem restoreFirst (base x y u v : K) :
    base*(1-u-v) + x*u + y*v = base + (x-base)*u + (y-base)*v := by grind

def cubic (t a b c d : K) :=
  (1-t)*a + t*b + ((1-t)^3-(1-t))*c + (t^3-t)*d

theorem endpoints (a b c d : K) :
    cubic 0 a b c d = a ∧ cubic 1 a b c d = b := by
  unfold cubic
  constructor <;> grind

theorem linearCase (t a b : K) :
    cubic t a b 0 0 = a+t*(b-a) := by unfold cubic; grind

theorem naturalContinuation (x a b c : K) :
    cubic 0 a b 0 c + x*(b-a-c) = a + x*(b-a-c) := by
  unfold cubic
  grind

theorem derivativeMatch (left right u v p m q sixth : K) (unit : 6*sixth = 1)
    (h : left*p+2*(left+right)*m+right*q = 6*(v-u)) :
    u + sixth*left*(p+2*m) = v - sixth*right*(2*m+q) := by grind

theorem polyCoordinate (x a b q r inv : K)
    (h : b*r = (x-a)*q) (hn : q*inv = 1) :
    a+b*r*inv = x := by grind

end Yulang.Statistics.Splines
