import Std

/-! Scalar identities for damped nonlinear least squares. Linearization,
existence of the triangular factor, statistical interpretation of intervals
and numerical convergence are not assumed consequences of these identities. -/
namespace Yulang.Statistics.Nonlinear

variable {K : Type} [Lean.Grind.CommRing K]

theorem residual (observed fitted jacobian step : K) :
    observed-(fitted+jacobian*step) = (observed-fitted)-jacobian*step := by grind

theorem reduction (before after : K) :
    before^2-after^2 = (before-after)*(before+after) := by grind

theorem predicted (residual change : K) :
    residual^2-(residual-change)^2 = 2*residual*change-change^2 := by grind

theorem damping (score fitted penalty : K) (h : score = fitted+penalty) :
    2*score-fitted = score+penalty := by grind

theorem scaled (j step s inv : K) (unit : s*inv = 1) :
    j*inv*(s*step) = j*step := by grind

theorem weighted (root err : K) : (root*err)^2 = root^2*err^2 := by grind

theorem prediction (sigma length precision inv : K)
    (unit : precision*inv = 1) :
    precision*(sigma^2*(length+inv)-sigma^2*length) = sigma^2 := by
  have h := congrArg (fun t => sigma^2*t) unit
  grind

end Yulang.Statistics.Nonlinear
