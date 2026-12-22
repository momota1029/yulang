import Std

/-! Algebra for baseline-category and cumulative-link regressions.
Probabilities and density ratios are inputs. No claim about the existence
of finite maximum likelihood estimates or about BFGS convergence. -/
namespace Yulang.Statistics.Categorical

variable {K : Type} [Lean.Grind.CommRing K]

theorem reference (a b c : K) : (a-c)-(b-c) = a-b := by grind

theorem groupedScore (a b c p q r : K) (norm : p+q+r = 1) :
    (a+b+c)*p-a + ((a+b+c)*q-b) + ((a+b+c)*r-c) = 0 := by
  have h := congrArg (fun x => (a+b+c)*x) norm
  grind

theorem multinomialInformation (p q r x y : K) (norm : p+q+r = 1) :
    p*(1-p)*x^2 - 2*p*q*x*y + q*(1-q)*y^2 =
      p*q*(x-y)^2 + r*(p*x^2+q*y^2) := by
  have h := congrArg (fun s => s*(p*x^2+q*y^2)) norm
  grind

theorem marginal (p q r a b c : K) (norm : p+q+r = 1) :
    let avg := p*a+q*b+r*c
    p*(a-avg) + q*(b-avg) + r*(c-avg) = 0 := by
  have h := congrArg (fun s => s*(p*a+q*b+r*c)) norm
  dsimp
  grind

theorem cumulative (p q r : K) :
    p+(q-p)+(r-q)+(1-r) = 1 := by grind

theorem orderedShift (bound slope origin x : K) :
    (bound+slope*origin)-slope*x = bound-slope*(x-origin) := by grind

theorem thresholdDirection (lo hi d₀ d₁ slope : K) :
    hi*(d₁-slope)-lo*(d₀-slope) = (lo-hi)*slope + hi*d₁ - lo*d₀ := by grind

theorem information (lo hi x y : K) :
    (hi*y-lo*x)^2 = hi^2*y^2-2*hi*lo*x*y+lo^2*x^2 := by grind

theorem orderedMarginal (a b c slope : K) :
    -a*slope+(a-b)*slope+(b-c)*slope+c*slope = 0 := by grind

theorem cutCounts (cumulative suffix n : Nat) (h : cumulative + suffix = n) :
    n - cumulative = suffix := by omega

theorem cutTail (cumulative n : Nat) (nonempty : 0 < cumulative) (below : cumulative < n) :
    0 < min cumulative (n-cumulative) ∧ 2 * min cumulative (n-cumulative) ≤ n := by omega

theorem rareLast : 9007199254740991 - (4683929878908585 + 4323269375832405) = 1 := by decide

end Yulang.Statistics.Categorical
