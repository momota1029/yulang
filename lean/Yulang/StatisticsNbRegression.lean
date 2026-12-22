import Std

/-! Algebra for the NB2 profile score at fixed mean. The likelihood,
digamma and trigamma values and reciprocal factors are inputs. Neither
differentiation nor convergence of the numerical search is formalized. -/
namespace Yulang.Statistics.NbRegression

variable {K : Type} [Lean.Grind.CommRing K]

theorem scoreGap (logR logTotal logMean psiR psiTotal d : K) :
    ((logR-psiR)-(logTotal-psiTotal)) - (d-(logTotal-logMean)) =
      psiTotal-psiR+logR-logMean-d := by grind

-- u = 1/(r+y), v = 1/(r+μ), d = y-μ.
theorem informationGap (d u v : K) (shift : v-u = d*u*v) :
    v-u-d*v*v = -(d*v)*(d*v)*u := by grind

theorem reciprocalDifference (r y a b : K)
    (start : r*a = 1) (finish : (r+y)*b = 1) :
    a-b = y*a*b := by grind

theorem powersDifference (w v s d c : K) (divided : (w-v)*d = s) :
    (w-v)*(w*d+c) = w*s+c*(w-v) := by grind

theorem poissonTerm (y mu : K) :
    (y-mu)^2-y = y^2-y-2*y*mu+mu^2 := by grind

theorem estimatedParameter (p : Nat) : p+1+1 = p+2 := by omega

end Yulang.Statistics.NbRegression
