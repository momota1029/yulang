import Std

/-! Algebra of representative likelihood equations. These claims are
conditional on the displayed scores and do not assert existence of
a finite optimum, convergence of a numeric solver or a sampling law. -/
namespace Yulang.Statistics.Fitting

variable {K : Type} [Lean.Grind.CommRing K]

-- At the fitted mean the linear term in the residual sum vanishes.
theorem shiftedSquares (ss centered n delta : K) (mean : centered = 0) :
    ss-2*delta*centered+n*delta^2 = ss+n*delta^2 := by grind

theorem normalScale (n inv ss : K) (count : n*inv = 1) :
    n*(ss*inv)-ss = 0 := by grind

-- The exponential score for rate vanishes at the reciprocal mean.
theorem rate (n mean total inv : K) (sum : total = n*mean) (ok : mean*inv = 1) :
    total*inv = n := by grind

-- The rate equation profiles out the rate for a fixed gamma shape.
theorem gammaRate (n mean total shape inv : K) (sum : total = n*mean)
    (ok : mean*inv = 1) : total*(shape*inv) = n*shape := by grind

-- Removing a log scale term before solving the shape equation is
-- invariant under a common change of units.
theorem commonLogShift (logMean meanLog offset : K) :
    (logMean+offset)-(meanLog+offset) = logMean-meanLog := by grind

-- Newton increment for the two coupled beta score equations.
theorem betaStep (a b c x y inv : K) (unit : (a*c-b*b)*inv = 1) :
    let u := (c*x-b*y)*inv
    let v := (a*y-b*x)*inv
    a*u+b*v = x ∧ b*u+c*v = y := by
  dsimp
  constructor
  · calc
      _ = x*((a*c-b*b)*inv) := by grind
      _ = x := by rw [unit]; grind
  · calc
      _ = y*((a*c-b*b)*inv) := by grind
      _ = y := by rw [unit]; grind

-- In mean and concentration coordinates the first column of the
-- Jacobian has opposite signs. The second column is rescaled by s.
theorem meanStep (a b c d x y inv : K) (unit : (a*d+b*c)*inv = 1) :
    let u := (d*x-c*y)*inv
    let v := (a*y+b*x)*inv
    a*u+c*v = x ∧ -b*u+d*v = y := by
  dsimp
  constructor
  · calc
      _ = x*((a*d+b*c)*inv) := by grind
      _ = x := by rw [unit]; grind
  · calc
      _ = y*((a*d+b*c)*inv) := by grind
      _ = y := by rw [unit]; grind

-- The derivative of a weighted mean with exponential weights is
-- a second central moment. This identity uses unnormalised sums.
theorem weightedSpread (w wx wxx m : K) (weighted : w*m = wx) :
    wxx-2*m*wx+m^2*w = wxx-m*wx := by grind

theorem aicShift (k likelihood amount : K) :
    (2*k-2*(likelihood+amount)) - (2*k-2*likelihood) = -2*amount := by grind

-- Each generated sample goes through the same re-estimation procedure.
def discrepancy (estimate : X → Model) (measure : Model → X → Value) (x : X) :=
  measure (estimate x) x

theorem refit (estimate : X → Model) (measure : Model → X → Value)
    (generate : Model → Seed → X) (x : X) (seeds : List Seed) :
    (seeds.map (generate (estimate x))).map (discrepancy estimate measure) =
    seeds.map (fun seed =>
      let y := generate (estimate x) seed
      measure (estimate y) y) := by
  simp [List.map_map, Function.comp_def, discrepancy]

theorem rankBounds (extreme repeats : Nat) (h : extreme ≤ repeats) :
    0 < extreme+1 ∧ extreme+1 ≤ repeats+1 := by omega

end Yulang.Statistics.Fitting
