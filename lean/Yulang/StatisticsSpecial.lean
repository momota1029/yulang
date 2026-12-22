import Std

/-! Rewriting recurrence and scale terms. The analytic identities
for Gamma and its derivatives are hypotheses, not proved here. -/
namespace Yulang.Statistics.Special

variable {K : Type} [Lean.Grind.CommRing K]

-- Given the recurrences for log(x+1) and psi(x+1), express the
-- difference at x without subtracting nearly equal large terms.
theorem gap (logx nextLog psi nextPsi inv shift : K)
    (l : nextLog = logx+shift) (p : nextPsi = psi+inv) :
    logx-psi = (nextLog-nextPsi) + (inv-shift) := by grind

-- B(x+1,y) = B(x,y) x / (x+y). Moving back by one step
-- multiplies by 1+y/x.
theorem beta (x y b next inv : K) (pos : x*inv = 1)
    (recurrence : next*(x+y) = b*x) :
    next*(1+y*inv) = b := by
  calc
    _ = next*(x+y)*inv := by grind
    _ = b := by rw [recurrence]; grind

theorem normalization (logNormal logDensity offset : K) :
    (logDensity+offset)-(logNormal+offset) = logDensity-logNormal := by grind

end Yulang.Statistics.Special
