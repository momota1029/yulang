import Std

/-! Identities used by Fisher scoring. The working standard deviation,
derivative and inverse factors are inputs, not facts about transcendental
functions or their binary64 implementations. -/
namespace Yulang.Statistics.Glm

variable {K : Type} [Lean.Grind.CommRing K]

def working (x derivative invStd : K) := x * derivative * invStd
def residual (y mu invStd : K) := (y-mu) * invStd

theorem weightedScore (x y mu d invStd : K) :
    working x d invStd * residual y mu invStd =
      x * (y-mu) * d * (invStd * invStd) := by
  unfold working residual
  grind

theorem information (x z d invStd : K) :
    working x d invStd * working z d invStd = x*z*(d*d)*(invStd*invStd) := by
  unfold working
  grind

theorem update (eta offset step : K) :
    (eta + step) + offset - (eta + offset) = step := by grind

theorem groupedScore (success failure p : K) :
    success * (1-p) - failure * p = success - (success + failure) * p := by grind

theorem groupedInformation (success failure p : K) :
    success * (p*(1-p)) + failure * (p*(1-p)) =
      (success + failure)*p*(1-p) := by grind

theorem countScore (x y mu invStd : K) (unit : mu * invStd * invStd = 1) :
    working x mu invStd * residual y mu invStd = x*(y-mu) := by
  rw [weightedScore]
  grind

theorem likelihoodDifference (sat dev₁ dev₂ : K) :
    (sat-dev₂)-(sat-dev₁) = dev₁-dev₂ := by grind

end Yulang.Statistics.Glm
