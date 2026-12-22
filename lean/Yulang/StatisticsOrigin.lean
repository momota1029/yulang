import Std

/-! Least squares with a fixed zero intercept. These identities concern
real-arithmetic prediction, rescaling and residual decomposition, not QR
backward error or a sampling distribution for the returned intervals. -/
namespace Yulang.Statistics.Origin

variable {K : Type} [Lean.Grind.CommRing K]

theorem scaleColumn (x b s inverse : K) (unit : s*inverse = 1) :
    (x*inverse)*(s*b) = x*b := by grind

theorem scaleContrast (x b inverse : K) :
    (x*inverse)*b = x*(inverse*b) := by grind

theorem weightedResidual (y pred rootW w : K) (square : rootW*rootW = w) :
    (rootW*y-rootW*pred)^2 = w*(y-pred)^2 := by grind

theorem uncenteredTotal (y pred w : K) :
    w*y^2 = w*pred^2 + w*(y-pred)^2 + 2*w*pred*(y-pred) := by grind

theorem noise (variance leverage : K) :
    variance*(1+leverage)-variance*leverage = variance := by grind

theorem degrees (n p : Nat) (h : p < n) : (n-p)+p = n := by omega

end Yulang.Statistics.Origin
