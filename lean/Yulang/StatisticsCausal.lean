import Std

/-! Pointwise algebra of treatment contrasts. The conditional expectations
and identification assumptions are inputs here. No sampling, positivity,
exchangeability, or large-sample conclusion follows from ring equalities. -/
namespace Yulang.Statistics.Causal

variable {K : Type} [Lean.Grind.CommRing K]

/-- Expected augmented score multiplied by e (1-e). True probabilities
and means are p, a and b. Working values are e, m and n. -/
def scaledScore (p a b e m n : K) :=
  e*(1-e)*(m-n) + p*(1-e)*(a-m) - (1-p)*e*(b-n)

theorem scoreRemainder (p a b e m n : K) :
    scaledScore p a b e m n - e*(1-e)*(a-b) =
      (p-e)*((1-e)*(a-m) + e*(b-n)) := by unfold scaledScore; grind

theorem correctPropensity (p a b m n : K) :
    scaledScore p a b p m n = p*(1-p)*(a-b) := by unfold scaledScore; grind

theorem correctResponses (p a b e : K) :
    scaledScore p a b e a b = e*(1-e)*(a-b) := by unfold scaledScore; grind

theorem treatedRemainder (p a b e n : K) :
    p*(1-e)*(a-n) - (1-p)*e*(b-n) - p*(1-e)*(a-b) =
      (p-e)*(b-n) := by grind

theorem overlapMass (p : K) :
    p*(1-p) = (1-p)*p := by grind

def difference (a₀ a₁ b₀ b₁ : K) := (a₁-a₀)-(b₁-b₀)

theorem additiveTrends (t s a b before after effect : K) :
    difference (a+t+before) (a+t+after+effect) (b+s+before) (b+s+after) =
      effect := by unfold difference; grind

theorem exchangeAxes (a b c d : K) :
    difference a b c d = difference a c b d := by unfold difference; grind

end Yulang.Statistics.Causal
