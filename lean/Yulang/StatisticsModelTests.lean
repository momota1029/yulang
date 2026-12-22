import Std

/-! Finite algebra for regression diagnostics. The projection
orthogonality condition is a hypothesis. The statistical reference
distributions, numerical rank thresholds and QR solves are outside it. -/
namespace Yulang.Statistics.ModelTests

variable {K : Type} [Lean.Grind.CommRing K]

theorem residualSplit (y first second : K) :
    (y-first)^2 = (y-second)^2 + (second-first)^2 +
                       2*(y-second)*(second-first) := by grind

theorem partialF (extra rss q df f : K) (eq : f*q*rss = extra*df) :
    (f*q+df)*rss = (extra+rss)*df := by grind

theorem splitBreak (a b c d e f : K)
    (before : a=b+c) (after : d=e+f) : (a+d)-(b+e) = c+f := by grind

theorem centeredProduct (x y a b : K) :
    (x-a)*(y-b) = x*y - x*b - a*y + a*b := by grind

theorem rescaleSquare (x scale : K) : (x*scale)^2 = x^2*scale^2 := by grind

theorem orthogonalCorrection (lengthSq dot : K) (unit : lengthSq = 1) :
    dot - dot*lengthSq = 0 := by grind

theorem withheldHistory (t lag n : Nat) (valid : lag ≤ t) (within : t < n) :
    t-lag < n-lag := by omega

theorem splitDegrees (n p start : Nat) (first : p < start) (last : start+p < n) :
    start-p+(n-start-p) = n-2*p := by omega

end Yulang.Statistics.ModelTests
