import Std

/-! Algebra and indexing used by the unit-root and stationarity tests.
These statements concern observations, lag alignment and the zero-padded
Bartlett window. They do not justify asymptotics or empirical tables. -/
namespace Yulang.Statistics.Stationarity

variable {K : Type} [Lean.Grind.CommRing K]

theorem adfEquation (x lag rho drift : K) :
    (x-lag) - ((rho-1)*lag + drift) = x - (rho*lag + drift) := by grind

theorem lagAvailable (t j k n : Nat) (pos : 1 ≤ j) (upper : j ≤ k)
    (start : k < t) (stop : t < n) :
    1 ≤ t-j ∧ t-j < n ∧ t-j-1 < n := by omega

theorem sameRange (t k maximum : Nat) (candidate : k ≤ maximum)
    (common : maximum < t) : k < t := by omega

-- Two observations j positions apart occur together in width-j windows.
theorem windowOverlap (i width j : Nat) (inWindow : j < width) :
    (i+width)-(i+j) = width-j := by omega

theorem windowStep (total past x old : K) :
    (total+x)-(past+old) = (total-past)+x-old := by grind

theorem varianceScaling (scale x y weight : K) :
    (scale*x)^2+weight*(scale*x)*(scale*y) = scale^2*(x^2+weight*x*y) := by grind

theorem trendShift (t b c s : K) :
    (b-c*s)+c*(t+s) = b+c*t := by grind

theorem interpolateEnd (a b : K) : a + 1*(b-a) = b := by grind

end Yulang.Statistics.Stationarity
